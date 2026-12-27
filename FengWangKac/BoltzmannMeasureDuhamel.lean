import FengWangKac.BoltzmannMeasureStability

/-! # Duhamel representation and propagation of the Laplace bound for every cutoff measure solution -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p q : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν ρ : Measure Velocity} {I : Finset (Fin n)}
open Sums
variable {P Q : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m m' : ℝ → Measure Velocity} {U : Velocity → ℝ}

namespace MeasureEquation

theorem gain_continuous (h : MeasureEquation b m) (hb : b.Cutoff) (P : UnitTest) :
    ContinuousOn (fun s => meanTest (gainLaw b (m s) (m s)) P.val) (Ici 0) := by
  suffices hl : LipschitzOnWith (4*b.mass).toNNReal
      (fun s => meanTest (gainLaw b (m s) (m s)) P.val) (Ici 0) from hl.continuousOn
  apply lipschitzOnWith_iff_norm_sub_le.mpr
  intro t ht s hs
  haveI := h.prob t ht
  haveI := h.prob s hs
  have he := (h.variation hb hs ht).gain hb
  have hu := he _ P.property.1 P.property.2
  have hl := he.symm _ P.property.1 P.property.2
  rw [Real.coe_toNNReal _ (mul_nonneg (by norm_num) hb.mass_pos.le),Real.norm_eq_abs,abs_le]
  unfold meanTest
  constructor <;> linarith

theorem duhamel (h : MeasureEquation b m) (hb : b.Cutoff) (P : UnitTest) (ht : 0 ≤ t) :
    meanTest (m t) P.val =
      exp (-b.mass*t)*meanTest (m 0) P.val +
      ∫ s in (0:ℝ)..t, b.mass*exp (-b.mass*(t-s))*meanTest (gainLaw b (m s) (m s)) P.val := by
  let E := fun s => exp (-b.mass*(t-s))
  let y := fun s => E s * meanTest (m s) P.val
  have hc : Continuous E := by unfold E; fun_prop
  have he : ContinuousOn y (Icc 0 t) :=
    hc.continuousOn.mul ((h.continuous P).mono Icc_subset_Ici_self)
  have hd (s) (hs : s ∈ Ioo (0:ℝ) t) : HasDerivAt y
      (b.mass*E s*meanTest (gainLaw b (m s) (m s)) P.val) s := by
    have hE : HasDerivAt E (E s*b.mass) s := by
      simpa only [E,mul_neg,mul_one,neg_neg] using
        (((hasDerivAt_id' s).const_sub t).const_mul (-b.mass)).exp
    have hy := (h.derivative P _ hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
    convert hE.mul hy using 1
    ring
  have hi : IntervalIntegrable (fun s => b.mass*E s*
      meanTest (gainLaw b (m s) (m s)) P.val) volume 0 t := by
    apply ContinuousOn.intervalIntegrable
    rw [uIcc_of_le ht]
    exact (continuous_const.mul hc).continuousOn.mul
      ((h.gain_continuous hb P).mono Icc_subset_Ici_self)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht he hd hi]
  simp [y,E]

theorem laplace (h : MeasureEquation b m) (hb : b.Cutoff)
    (h₀ : LaplaceBound (m 0) B) (ht : 0 ≤ t) : LaplaceBound (m t) B := by
  haveI := h.prob 0 le_rfl
  rw [h.eq_wild hb ht]
  exact h₀.wild hb ht

end MeasureEquation

end FengWangKac.Boltzmann
