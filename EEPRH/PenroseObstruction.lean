/-!
# Native-carrier obstruction lemmas motivated by the Penrose campaign

The Penrose terminal-sharing experiment has a source coalition that is
authorized to reconstruct, while the corresponding proper subset of the
fully masked terminal sharing is independent of the secret.  The theorem
below isolates the deterministic logical core: a secret-independent view
cannot be converted into a correctly decodable view by local postprocessing.

This is not a theorem that every possible Penrose extension is
Euler-incompatible.  It is the exact access-structure obstruction used by the
frozen Penrose HSS carrier.
-/

namespace EEPRH

/--
If two distinct secrets give the same available view, no postprocessing of
that view can produce an output that correctly decodes both secrets.
-/
theorem no_correct_conversion_of_indistinguishable_view
    {Secret View Target : Type}
    (terminalView : Secret → View)
    (convert : View → Target)
    (decode : Target → Secret)
    (correct :
      Function.LeftInverse decode (fun s => convert (terminalView s)))
    (s t : Secret)
    (hdistinct : s ≠ t)
    (hindistinguishable : terminalView s = terminalView t) :
    False := by
  have hsame :
      decode (convert (terminalView s)) =
        decode (convert (terminalView t)) :=
    congrArg (fun v => decode (convert v)) hindistinguishable
  rw [correct s, correct t] at hsame
  exact hdistinct hsame

/--
No correct converter exists when every secret has the same available view
and the secret type contains two distinct values.
-/
theorem no_correct_converter_of_constant_view
    {Secret View Target : Type}
    (terminalView : Secret → View)
    (hconstant : ∀ s t : Secret, terminalView s = terminalView t)
    (s t : Secret)
    (hdistinct : s ≠ t) :
    ¬ ∃ (convert : View → Target) (decode : Target → Secret),
        Function.LeftInverse decode (fun x => convert (terminalView x)) := by
  rintro ⟨convert, decode, correct⟩
  exact no_correct_conversion_of_indistinguishable_view
    terminalView convert decode correct s t hdistinct (hconstant s t)

/--
Three positive cohomological degrees cannot be retained in a
two-dimensional ordinary cup-product carrier.
-/
theorem three_degree_one_products_exceed_dimension :
    2 < 1 + 1 + 1 := by
  decide

end EEPRH
