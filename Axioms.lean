import Pivato

-- Each claim is checked against its frozen `Prop` from `Pivato/Statement.lean` by type.
example : Pivato.PivatoCounterexample := Pivato.pivatoCounterexample
example : ¬ Pivato.PivatoPart1 := Pivato.not_pivatoPart1

#print axioms Pivato.pivatoCounterexample
#print axioms Pivato.not_pivatoPart1
