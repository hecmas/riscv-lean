import Sail

/-!
  # The monad laws of Sail's free monad

  Sail's Lean library runs instructions in a free monad of effects (`Sail.ArchSem.FreeM`): a
  program is `pure a`, or an effect and a continuation on its result. The library gives it a
  `Monad` instance but no `LawfulMonad` one, so `simp` cannot reassociate binds, which the
  generated model and the skeletons nest differently. The laws hold by induction on the program.

  An instruction that can exit early runs in an exception layer over the same monad
  (`PreSailME`), which `PreSailME.run` leaves, and into which `liftM` brings a program of the plain
  monad. Running a lifted program gives it back, and a bind passes through: `run_liftM_bind` and
  `run_map_liftM`, by induction too.
-/

namespace Sail.ArchSem.FreeM

universe u v w

variable {Eff : Type v} [Effect.{u, v} Eff] {α β γ : Type w}

/-- Binding a program to `pure` gives it back. -/
theorem bind_pure_eq (x : FreeM Eff α) : x.bind (fun a => .pure a) = x := by
  induction x with
  | pure a => rfl
  | impure call cont ih =>
    simp only [FreeM.bind]
    congr
    funext r
    exact ih r

/-- Binds associate. -/
theorem bind_assoc_eq (x : FreeM Eff α) (f : α → FreeM Eff β) (g : β → FreeM Eff γ) :
    (x.bind f).bind g = x.bind (fun a => (f a).bind g) := by
  induction x with
  | pure a => rfl
  | impure call cont ih =>
    simp only [FreeM.bind]
    congr
    funext r
    exact ih r

/-- Binding the constructor `pure`, which Sail writes for the monad's `pure` (`sail_assert`
  does), runs the continuation. -/
@[simp] theorem pure_bind' (a : α) (f : α → FreeM Eff β) : FreeM.pure a >>= f = f a := rfl

/-- Mapping over the constructor `pure` applies the function. -/
@[simp] theorem map_pure' (g : α → β) (a : α) : g <$> FreeM.pure (Eff := Eff) a = pure (g a) := rfl

/-- The free monad is lawful. -/
instance : LawfulMonad (FreeM Eff) := LawfulMonad.mk'
  (id_map := fun x => bind_pure_eq x)
  (pure_bind := fun _ _ => rfl)
  (bind_assoc := fun x f g => bind_assoc_eq x f g)

end Sail.ArchSem.FreeM

namespace Sail.ArchSem.PreSail

variable [Arch] {ue : Type} {α β : Type}

/-- Leaving the exception layer of `pure a` gives `pure a`. -/
@[simp] theorem PreSailME.run_pure (a : α) : PreSailME.run (ue := ue) (pure a) = pure a := rfl

/-- Running a lifted program, then a continuation, is the program, then the continuation run. -/
@[simp] theorem PreSailME.run_liftM_bind (m : PreSailM ue α) (f : α → PreSailME ue β β) :
    PreSailME.run (liftM m >>= f) = m >>= fun a => PreSailME.run (f a) := by
  induction m with
  | pure a => rfl
  | impure eff cont ih =>
    change FreeM.impure eff (fun v => PreSailME.run (liftM (cont v) >>= f))
      = FreeM.impure eff (fun v => cont v >>= fun a => PreSailME.run (f a))
    congr
    funext v
    exact ih v

/-- Running a lifted program, with its result mapped, is the program with its result mapped. -/
@[simp] theorem PreSailME.run_map_liftM (g : α → β) (m : PreSailM ue α) :
    PreSailME.run (g <$> (liftM m : PreSailME ue β α)) = g <$> m := by
  rw [← bind_pure_comp, run_liftM_bind]
  simp

end Sail.ArchSem.PreSail
