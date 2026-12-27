import FengWangKac.BoltzmannConfiguration
import FengWangKac.BoltzmannRate

/-! # Collision reversal on particle configurations with an angular parameter -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {V : Configuration n} {p : Pair} {z u : Velocity}
  {σ τ : Direction} {r s : ℝ}
variable {W : Rate} {F : Configuration n → ℝ} {f : Velocity → ℝ}

open scoped ENNReal

abbrev Attempt (n : ℕ) := Configuration n × Direction
abbrev attempts (n : ℕ) : Measure (Attempt n) := volume.prod surface

def event (i j : Fin n) (x : Attempt n) : Event := (extract i j x.1,x.2)
def nextState (i j : Fin n) (x : Attempt n) := collide i j x.1 x.2

theorem continuous_event (i j : Fin n) : Continuous (event i j) :=
  ((continuous_extract i j).comp continuous_fst).prodMk continuous_snd

def splitEvent (h : i ≠ j) : Attempt n ≃ᵐ Event × Others i j :=
  ((MeasurableEquiv.prodCongr (separate h) (MeasurableEquiv.refl Direction)).trans
    MeasurableEquiv.prodAssoc).trans
    ((MeasurableEquiv.prodCongr (MeasurableEquiv.refl Pair) MeasurableEquiv.prodComm).trans
      MeasurableEquiv.prodAssoc.symm)

theorem splitEvent_apply (h : i ≠ j) (x : Attempt n) :
    splitEvent h x = (event i j x,(separate h x.1).2) := by rfl

theorem splitEvent_preserving (h : i ≠ j) :
    MeasurePreserving (splitEvent h) (attempts n) (events.prod volume) := by
  have ha := (measurePreserving_prodAssoc (volume : Measure Pair) (volume : Measure (Others i j))
    surface).comp ((separate_preserving h).prod (MeasurePreserving.id surface))
  have hb := (MeasurePreserving.id (volume : Measure Pair)).prod
    (Measure.measurePreserving_swap (μ := (volume : Measure (Others i j))) (ν := surface))
  exact (measurePreserving_prodAssoc volume surface volume).symm.comp (hb.comp ha)

def particleReversal (h : i ≠ j) : Attempt n ≃ᵐ Attempt n :=
  ((splitEvent h).trans (MeasurableEquiv.prodCongr reversal (MeasurableEquiv.refl _))).trans
    (splitEvent h).symm

theorem particleReversal_preserving (h : i ≠ j) :
    MeasurePreserving (particleReversal h) (attempts n) (attempts n) :=
  (splitEvent_preserving h).symm.comp
    ((reversal_preserving.prod (MeasurePreserving.id volume)).comp (splitEvent_preserving h))

theorem split_reversal (h : i ≠ j) (x : Attempt n) :
    splitEvent h (particleReversal h x) = (reversal (event i j x),(separate h x.1).2) :=
  (splitEvent h).apply_symm_apply _

@[simp] theorem event_reversal (h : i ≠ j) (x : Attempt n) :
    event i j (particleReversal h x) = reversal (event i j x) :=
  congrArg Prod.fst (split_reversal h x)

@[simp] theorem particleReversal_fst (h : i ≠ j) (x : Attempt n) :
    (particleReversal h x).1 = nextState i j x := by
  apply (separate h).injective
  rw [nextState,collide,if_neg h,separate_replace h]
  apply Prod.ext
  · rw [separate_fst]
    exact (congrArg before (event_reversal h x)).trans (before_reverse _)
  have hs := congrArg Prod.snd (split_reversal h x)
  exact hs

@[simp] theorem particleReversal_twice (h : i ≠ j) (x : Attempt n) :
    particleReversal h (particleReversal h x) = x := by
  apply (splitEvent h).injective
  rw [split_reversal,event_reversal,splitEvent_apply]
  have hs := congrArg Prod.snd (split_reversal h x)
  exact Prod.ext (reverse_reverse _) hs

@[simp] theorem nextState_reversal (h : i ≠ j) (x : Attempt n) :
    nextState i j (particleReversal h x) = x.1 := by
  rw [← particleReversal_fst h,particleReversal_twice]

namespace Rate

def particleLaw (W : Rate) (i j : Fin n) :=
  (attempts n).withDensity (fun x => ENNReal.ofReal (W (event i j x)))

theorem particle_preserving (W : Rate) (h : i ≠ j) :
    MeasurePreserving (particleReversal h) (W.particleLaw i j) (W.particleLaw i j) := by
  apply preserve_density (particleReversal_preserving h)
  intro x
  rw [event_reversal,W.reverse_eq]

theorem particle_integral (W : Rate) (h : i ≠ j) (H : Configuration n → Configuration n → ℝ) :
    (∫ x, H (nextState i j x) x.1 ∂W.particleLaw i j) =
      ∫ x, H x.1 (nextState i j x) ∂W.particleLaw i j := by
  simpa only [particleReversal_fst,nextState_reversal] using
    (W.particle_preserving h).integral_comp' (fun x => H x.1 (nextState i j x))

end Rate
end FengWangKac.Boltzmann
