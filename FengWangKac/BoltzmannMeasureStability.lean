import FengWangKac.BoltzmannMeasureEquation

/-! # Stability and uniqueness of cutoff Maxwell solutions in total variation -/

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

theorem stability (h : MeasureEquation b m) (h' : MeasureEquation b m')
    (hb : b.Cutoff) (h₀ : VariationBound (m 0) (m' 0) A) (ht : 0 ≤ t) :
    VariationBound (m t) (m' t) (A * exp (b.mass*t)) := by
  let X := fun s (P : UnitTest) => meanTest (m s) P.val - meanTest (m' s) P.val
  let Y := fun s P => X s P * exp (-b.mass*s)
  intro φ hφ hu
  suffices Y t ⟨φ,hφ,hu⟩ ≤ A by
    unfold Y at this
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at this
    exact this
  refine family_maximum (Y := Y) (L := 2*b.mass) (D := 2)
    (mul_nonneg (by norm_num) hb.mass_pos.le) ht ?_ ?_ ?_ ?_ _
  · intro P
    exact (((h.continuous P).sub (h'.continuous P)).mono (fun _ hs => hs.1)).mul
      (continuous_const.mul continuous_id).rexp.continuousOn
  · intro P
    simpa only [Y,X,meanTest,mul_zero,exp_zero,mul_one] using h₀ _ P.property.1 P.property.2
  · intro s hs P
    haveI := h.prob s hs.1
    haveI := h'.prob s hs.1
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.mass_pos.le) hs.1)
    exact (mul_le_mul_of_nonneg_right
      (variation_trivial (μ := m s) (ν := m' s) _ P.property.1 P.property.2)
      (exp_pos _).le).trans (mul_le_of_le_one_right (by norm_num) he)
  intro s hs M hM P
  haveI := h.prob s hs.1.le
  haveI := h'.prob s hs.1.le
  have he := exp_pos (-b.mass*s)
  have hm : VariationBound (m s) (m' s) (M/exp (-b.mass*s)) := by
    intro ψ hψ hv
    exact (le_div_iff₀ he).mpr (hM ⟨ψ,hψ,hv⟩)
  have hg := (le_div_iff₀ he).mp (show
      meanTest (gainLaw b (m s) (m s)) P.val - meanTest (gainLaw b (m' s) (m' s)) P.val ≤
        2*M/exp (-b.mass*s) by
    rw [mul_div_assoc]
    exact hm.gain hb _ P.property.1 P.property.2)
  have hd := ((h.derivative P s hs.1.le).sub (h'.derivative P s hs.1.le)).hasDerivAt
    (Ici_mem_nhds hs.1)
  have hk : HasDerivAt (fun v => exp (-b.mass*v)) (exp (-b.mass*s)*(-b.mass)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (-b.mass)).exp
  refine ⟨_,hd.mul hk,?_⟩
  simp only [Y,X,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left hg hb.mass_pos.le]

theorem unique (h : MeasureEquation b m) (h' : MeasureEquation b m')
    (hb : b.Cutoff) (h₀ : m 0 = m' 0) (ht : 0 ≤ t) : m t = m' t := by
  haveI := h.prob t ht
  haveI := h'.prob t ht
  apply VariationBound.eq
  have h₁ : VariationBound (m 0) (m' 0) 0 := by
    intro φ _ _
    rw [h₀,sub_self]
  simpa only [zero_mul] using h.stability h' hb h₁ ht

theorem eq_wild (h : MeasureEquation b m) (hb : b.Cutoff) (ht : 0 ≤ t) :
    m t = wildCurve b (m 0) t := by
  haveI := h.prob 0 le_rfl
  exact h.unique (wild_solution hb) hb (wild_zero _ _).symm ht

end MeasureEquation

end FengWangKac.Boltzmann
