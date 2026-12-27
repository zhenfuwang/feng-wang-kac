import FengWangKac.BoltzmannMaxwellMoments
import FengWangKac.BoltzmannJointWeight

/-! # Gaussian joint weights for the multiplicative entropy estimate -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ τ : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure (Configuration n)} {I : Finset (Fin n)}
open Sums Sharp.Rosenthal Finset

def energyWeight (δ : ℝ) (v : Velocity) := exp (δ*‖v‖^2)

theorem energyWeight_one (hd : 0 ≤ δ) (v : Velocity) : 1 ≤ energyWeight δ v :=
  one_le_exp (mul_nonneg hd (sq_nonneg _))

theorem energyWeight_power (δ r : ℝ) (v : Velocity) :
    energyWeight δ v ^ r = exp ((r*δ)*‖v‖^2) := by
  rw [energyWeight,← Real.exp_mul]
  congr 1
  ring

theorem energyWeight_product (δ r : ℝ) (V : Configuration n) (I : Finset (Fin n)) :
    ∏ i ∈ I, energyWeight δ (V i) ^ r = exp ((r*δ)*partialEnergy I V) := by
  simp only [energyWeight_power,partialEnergy,mul_sum,exp_sum]

theorem LaplaceBound.weight [SFinite μ] (h : LaplaceBound μ B)
    (hd : 0 < δ) (hr : 2 < r) (hb : 2*B*(r*δ) < 1) :
    PowerWeight μ (energyWeight δ) r (gaussianFactor B (r*δ)) := by
  refine ⟨hr,by unfold energyWeight; fun_prop,energyWeight_one hd.le,?_⟩
  simp only [energyWeight_power]
  exact h.energy (by positivity) hb

theorem JointTransform.weight [IsProbabilityMeasure ν] (h : JointTransform ν C B)
    (hc : 1 ≤ C) (hd : 0 < δ) (hr : 2 < r) (hb : 2*B*(r*δ) < 1) :
    Joint ν (energyWeight δ) r (C*gaussianFactor B (r*δ)) := by
  intro I
  by_cases hi : I = ∅
  · simpa only [hi,Finset.card_empty,pow_zero,Finset.prod_empty] using
      (show Expected ν (fun _ => 1) 1 from Expected.const _ 1)
  simp only [energyWeight_product]
  have ht := h.energy (zero_le_one.trans hc) (by positivity) hb I
  apply ht.trans
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right
    (le_self_pow₀ hc (card_pos.mpr (nonempty_iff_ne_empty.mpr hi)).ne')
    (pow_nonneg (gaussianFactor_pos hb).le _)

theorem SubsetMoments.joint (hi : Integrable F) (h : SubsetMoments F B)
    (hd : 0 < δ) (hr : 2 < r) (hb : 2*B*(r*δ) < 1) :
    Joint (ParticleFisher.law F) (energyWeight δ) r (gaussianFactor B (r*δ)) := by
  intro I
  haveI := ParticleFisher.finite_law hi
  simpa only [energyWeight_product,one_mul] using h.1.energy zero_le_one (by positivity) hb I

end FengWangKac.Boltzmann
