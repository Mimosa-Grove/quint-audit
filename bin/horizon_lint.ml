(** The coverage-horizon lint: the debt clock over
    docs/coverage-horizons.jdn. Fails (exit 1) while an owner-nil row
    survives undischarged; a registry it cannot parse is exit 2. The same
    [Horizons.check] runs in the suite's `horizons` group; this binary is
    the CI job. Licence: AGPLv3 - see LICENSE. See README.md (Coverage
    horizons). *)

open Quint_audit
open Cmdliner

let default_registry = "docs/coverage-horizons.jdn"

let registry_arg =
  Arg.(
    value
    & opt string default_registry
    & info [ "registry" ] ~docv:"PATH"
        ~doc:"Path to the coverage-horizon registry.")

let lint registry =
  match
    match Sys.file_exists registry with
    | false -> Error (Printf.sprintf "%s: no such file" registry)
    | true -> (
      try
        let ic = open_in_bin registry in
        Fun.protect
          ~finally:(fun () -> close_in_noerr ic)
          (fun () ->
            let n = in_channel_length ic in
            Ok (really_input_string ic n))
      with Sys_error message -> Error message)
  with
  | Error reason ->
      Printf.eprintf "horizon-lint: %s\n" reason;
      2
  | Ok text -> (
    match Horizons.parse text with
    | Error reason ->
        Printf.eprintf "horizon-lint: %s\n" reason;
        2
    | Ok rows -> (
      let failures = Horizons.check rows in
      List.iter
        (fun failure -> Printf.printf "horizon-lint: FAIL %s\n" failure)
        failures;
      Printf.printf "%d row(s), %d failure(s)\n" (List.length rows)
        (List.length failures);
      if failures = [] then begin
        Printf.printf "horizon-lint: PASS\n";
        0
      end
      else 1))

let () =
  let doc = "the coverage-horizon debt clock over the registry" in
  let info = Cmd.info "quint-audit-horizons" ~doc in
  let cmd =
    Cmd.v info Term.(const lint $ registry_arg)
  in
  let code = Cmd.eval' ~term_err:2 cmd in
  exit (match code with 123 | 124 | 125 -> 2 | code -> code)
