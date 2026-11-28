(** The three-state run discipline, mirroring spec/rundisc.qnt.

    [classify] is the OCaml mirror of the spec's [classifyRun]: passed needs
    a completed run - rc 0 and the run's own success summary, or a 0.34
    observation outcome at rc 0 with no failure summary; failed needs rc
    nonzero and failure evidence - the run's own failure summary, a 0.34
    observation outcome (the `[not observed]` QL004 red) or an auto-checked
    invariant failure; everything else, including the masked-crash shape (rc
    0 with empty output) and a timeout, is did-not-run. The observable-fact
    domain is the spec's full 288-cell cross product (the obligations table
    pins it). See spec/rundisc.qnt and README.md (How
    it works). Licence: AGPLv3 - see LICENSE. *)

type rc_class = Zero | Nonzero | No_rc

(* The 0.34 observation outcome of a run, keyed on the exit code: rc 0 is a
   completed no-violation run (observed, or the auto-checked warning line);
   `[not observed]` at rc nonzero is the QL004 red carried as a failed run;
   rc none is never a pass. *)
type obs = Obs_none | Observed | Not_reached

type facts = {
  rc : rc_class;
  timed_out : bool;
  success_summary : bool;
  failure_summary : bool;
  empty_output : bool;
  observation : obs;
  auto_inv_fail : bool;
}

type outcome = Passed | Failed | Did_not_run

let classify f =
  if f.timed_out then Did_not_run
  else if f.empty_output then Did_not_run
  else if f.rc = No_rc then Did_not_run
  else if f.observation <> Obs_none && not f.failure_summary then
    (if f.rc = Zero then Passed else Failed)
  else if f.rc = Zero && f.success_summary then Passed
  else if
    f.rc = Nonzero
    && (f.failure_summary || f.observation <> Obs_none || f.auto_inv_fail)
  then Failed
  else Did_not_run

let verdict f = match classify f with Failed -> true | Passed | Did_not_run -> false

let string_of_outcome = function
  | Passed -> "passed"
  | Failed -> "failed"
  | Did_not_run -> "did-not-run"

let string_of_obs = function
  | Obs_none -> "none"
  | Observed -> "observed"
  | Not_reached -> "not-reached"

(* The init-returns-false shape (QL007's object), mirroring the spec's
   [initReturnsFalse]: the init run's own failure summary with no
   auto-checked-invariant fact. A 0.34 auto-check failure is never this
   shape - the violated-invariant fact is owned by the driven checks
   (QL010), and the pinned runner change drives init runs with
   --no-invariant under 0.34, so the auto-check cannot fire in an init run
   at all. *)
let init_returns_false f =
  f.rc = Nonzero && f.failure_summary && not f.auto_inv_fail

(* The backend-provenance layer (spec/rundisc.qnt).
    A TypeScript `passed` is not evidence: a false init reports the same shape
    there. An unpinned backend is never evidence. A TypeScript failure (an
    init error) stays evidence. *)
type evidence = Evidence of outcome | Not_evidence

let init_verdict backend f =
  match backend with
  | "rust" -> Evidence (classify f)
  | "typescript" -> (
      match classify f with Passed -> Not_evidence | outcome -> Evidence outcome)
  | _ -> Not_evidence

let string_of_evidence = function
  | Evidence outcome -> string_of_outcome outcome
  | Not_evidence -> "not-evidence"

(* The full 288-cell fact domain (3 rc x 16 summary/timeout/empty x 3
   observation outcomes x 2 auto-check facts), mirroring the spec's
   FactUniverse. *)
let all_facts () =
  let rcs = [ Zero; Nonzero; No_rc ] in
  let bools = [ true; false ] in
  let observations = [ Obs_none; Observed; Not_reached ] in
  List.concat_map
    (fun rc ->
       List.concat_map
         (fun timed_out ->
           List.concat_map
             (fun success_summary ->
               List.concat_map
                 (fun failure_summary ->
                   List.concat_map
                     (fun empty_output ->
                       List.concat_map
                         (fun observation ->
                           List.map
                             (fun auto_inv_fail ->
                               { rc; timed_out; success_summary; failure_summary;
                                 empty_output; observation; auto_inv_fail })
                             bools)
                         observations)
                     bools)
                 bools)
             bools)
         bools)
    rcs
