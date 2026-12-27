import FengWangKac.BoltzmannSingleCollision

/-! # Collision geometry after conditioning on the first block -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {i l : Fin m} {W : Rate} {e : Fin j ⊕ Fin m ≃ Fin n} {L : ℝ}

def tailIndex (e : Fin j ⊕ Fin m ≃ Fin n) (i : Fin m) := e (.inr i)

theorem tail_ne (e : Fin j ⊕ Fin m ≃ Fin n) (hi : i ≠ l) :
    tailIndex e i ≠ tailIndex e l := e.injective.ne (by simpa)

theorem extract_join (e : Fin j ⊕ Fin m ≃ Fin n) (x : Configuration j) (Y : Configuration m)
    (i l : Fin m) :
    extract (tailIndex e i) (tailIndex e l) (joinBlocks e (x,Y)) = extract i l Y := by
  simp only [extract,tailIndex,joinBlocks_apply,Sum.elim_inr]

theorem collide_join (e : Fin j ⊕ Fin m ≃ Fin n) (x : Configuration j) (Y : Configuration m)
    (hi : i ≠ l) (σ : Direction) :
    collide (tailIndex e i) (tailIndex e l) (joinBlocks e (x,Y)) σ =
      joinBlocks e (x,collide i l Y σ) := by
  rw [collide,if_neg (tail_ne e hi),extract_join,collide,if_neg hi]
  funext k
  obtain ⟨k,rfl⟩ := e.surjective k
  cases k <;> simp [replacePair,tailIndex,joinBlocks_apply,e.injective.eq_iff]

def joinAttempt (e : Fin j ⊕ Fin m ≃ Fin n) :
    Configuration j × Attempt m ≃ᵐ Attempt n :=
  MeasurableEquiv.prodAssoc.symm.trans
    (MeasurableEquiv.prodCongr (joinBlocks e) (MeasurableEquiv.refl Direction))

theorem event_join (e : Fin j ⊕ Fin m ≃ Fin n) (x : Configuration j)
    (z : Attempt m) (i l : Fin m) :
    event (tailIndex e i) (tailIndex e l) (joinAttempt e (x,z)) = event i l z :=
  Prod.ext (extract_join e x z.1 i l) rfl

theorem target_join (W : Rate) (e : Fin j ⊕ Fin m ≃ Fin n) (x : Configuration j)
    (z : Attempt m) (hi : i ≠ l) :
    (W.particle (tail_ne e hi)).target (joinAttempt e (x,z)) =
      joinBlocks e (x,(W.particle hi).target z) := by
  rw [Rate.particle_target,Rate.particle_target]
  exact collide_join e x z.1 hi z.2

theorem join_jump (W : Rate) (e : Fin j ⊕ Fin m ≃ Fin n) (hi : i ≠ l) :
    MeasurePreserving (joinAttempt e) (volume.prod (W.particle hi).law)
      (W.particle (tail_ne e hi)).law := by
  letI : SFinite ((volume : Measure (Configuration j)).prod (volume : Measure (Configuration m))) :=
    Measure.prod.instSFinite (μ := (volume : Measure (Configuration j)))
      (ν := (volume : Measure (Configuration m)))
  have he : MeasurePreserving (joinBlocks e)
      ((volume : Measure (Configuration j)).prod (volume : Measure (Configuration m))) volume :=
    measurePreserving_joinBlocks e
  have hp : MeasurePreserving (joinAttempt e) (volume.prod (attempts m)) (attempts n) :=
    (he.prod (MeasurePreserving.id surface)).comp
      (measurePreserving_prodAssoc (volume : Measure (Configuration j))
        (volume : Measure (Configuration m)) surface).symm
  rw [Jump.law,Jump.law,prod_withDensity_right (W.particle hi).measurable.ennreal_ofReal]
  exact weighted_equiv hp fun z =>
    congrArg (fun y => ENNReal.ofReal (W y)) (event_join e z.1 z.2 i l)

theorem joined_log (W : Rate) (hf : PositiveDensity f) (e : Fin j ⊕ Fin m ≃ Fin n)
    (hi : i ≠ l) (F : Configuration n → ℝ) (x : Configuration j) (z : Attempt m) :
    (W.particle (tail_ne e hi)).logFlux F (tensorDensity f) (joinAttempt e (x,z)) =
      (W.particle hi).logFlux (fun Y => F (joinBlocks e (x,Y))) (tensorDensity f) z := by
  rw [logFlux_eq W hf,logFlux_eq W hf,target_join,event_join]
  rfl

end FengWangKac.Boltzmann
