module

public import Research.LanguageFamilies.Grammar

@[expose] public section

/-! Compact terminal-first rules with unit and empty productions.
State and stack symbols will give a finite set of variables. -/
namespace NNExpressivity.Families.NDG

structure Rules (A X : Type) where
  empty : X → Prop
  leaf : X → A → Prop
  unit : X → X → Prop
  one : X → A → X → Prop
  two : X → A → X → X → Prop

inductive Yield {A X : Type} (g : Rules A X) : X → List A → Prop
  | empty {x} : g.empty x → Yield g x []
  | leaf {x a} : g.leaf x a → Yield g x [a]
  | unit {x y w} : g.unit x y → Yield g y w → Yield g x w
  | one {x a y w} : g.one x a y → Yield g y w → Yield g x (a :: w)
  | two {x a y z u v} : g.two x a y z → Yield g y u → Yield g z v → Yield g x (a :: (u ++ v))

end NNExpressivity.Families.NDG
