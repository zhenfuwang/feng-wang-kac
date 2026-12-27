import FengWangKac.BoltzmannUniformVariation

/-! # Stability and uniqueness for bounded collision rates -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : Velocity → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}
variable {rate source : ℝ → ℝ}
variable {Φ Ψ : Configuration n → ℝ} {U₀ D₀ M₀ R₀ K₁ K₂ : ℝ}
variable {χ ψ₀ : Pair → ℝ} {e₀ : ℝ} {ζ₀ : Direction → ℝ}
variable {U' V' a' b' c' d' : Configuration n}
variable {P₁ P₂ : Pair → ℝ} {A₁ A₂ : Set Pair} {T₁ T₂ : ℝ} {x₀ y₀ z₀ : Velocity}
open scoped ContDiff
variable {H₁ H₂ H₃ : Set Velocity} {A₃ A₄ : Set Pair}

namespace Uniformization
variable {Φ₀ : Pair → ℝ} {ρ₁ ρ₂ : Measure Pair} {m₁ : ℕ → Measure Velocity}
variable {curve curve' : ℝ → Measure Velocity} {ι : Type*} {weights : ι → ℝ} {laws : ι → Measure Velocity}

namespace Equation

theorem stability (h : Equation W curve) (h' : Equation W curve')
    (hb : Clock W L) (h₀ : VariationBound (curve 0) (curve' 0) A) (ht : 0 ≤ t) :
    VariationBound (curve t) (curve' t) (A * exp (L*t)) := by
  let X := fun s (P : UnitTest) => meanTest (curve s) P.val - meanTest (curve' s) P.val
  let Y := fun s P => X s P * exp (-L*s)
  intro φ hφ hu
  suffices Y t ⟨φ,hφ,hu⟩ ≤ A by
    unfold Y at this
    rw [neg_mul,exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at this
    exact this
  refine family_maximum (Y := Y) (L := 2*L) (D := 2)
    (mul_nonneg (by norm_num) hb.positive.le) ht ?_ ?_ ?_ ?_ _
  · intro P
    exact (((h.continuous P).sub (h'.continuous P)).mono (fun _ hs => hs.1)).mul
      (continuous_const.mul continuous_id).rexp.continuousOn
  · intro P
    simpa only [Y,X,meanTest,mul_zero,exp_zero,mul_one] using h₀ _ P.property.1 P.property.2
  · intro s hs P
    haveI := h.prob s hs.1
    haveI := h'.prob s hs.1
    have he := exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr hb.positive.le) hs.1)
    exact (mul_le_mul_of_nonneg_right
      (variation_trivial (μ := curve s) (ν := curve' s) _ P.property.1 P.property.2)
      (exp_pos _).le).trans (mul_le_of_le_one_right (by norm_num) he)
  intro s hs M hM P
  haveI := h.prob s hs.1.le
  haveI := h'.prob s hs.1.le
  have he := exp_pos (-L*s)
  have hm : VariationBound (curve s) (curve' s) (M/exp (-L*s)) := by
    intro ψ hψ hv
    exact (le_div_iff₀ he).mpr (hM ⟨ψ,hψ,hv⟩)
  have hg := (le_div_iff₀ he).mp (show
      meanTest (update W L (curve s) (curve s)) P.val - meanTest (update W L (curve' s) (curve' s)) P.val ≤
        2*M/exp (-L*s) by
    rw [mul_div_assoc]
    exact hb.update_distance hm _ P.property.1 P.property.2)
  have hd := ((h.derivative hb P s hs.1.le).sub (h'.derivative hb P s hs.1.le)).hasDerivAt
    (Ici_mem_nhds hs.1)
  have hk : HasDerivAt (fun v => exp (-L*v)) (exp (-L*s)*(-L)) s := by
    simpa using ((hasDerivAt_id' s).const_mul (-L)).exp
  refine ⟨_,hd.mul hk,?_⟩
  simp only [Y,X,Pi.sub_apply]
  linarith only [mul_le_mul_of_nonneg_left hg hb.positive.le]

theorem unique (h : Equation W curve) (h' : Equation W curve')
    (hb : Clock W L) (h₀ : curve 0 = curve' 0) (ht : 0 ≤ t) : curve t = curve' t := by
  haveI := h.prob t ht
  haveI := h'.prob t ht
  apply VariationBound.eq
  have h₁ : VariationBound (curve 0) (curve' 0) 0 := by
    intro φ _ _
    rw [h₀,sub_self]
  simpa only [zero_mul] using h.stability h' hb h₁ ht

theorem eq_trajectory (h : Equation W curve) (hb : Clock W L) (ht : 0 ≤ t) :
    curve t = trajectory W L (curve 0) t := by
  haveI := h.prob 0 le_rfl
  exact h.unique (trajectory_solves hb) hb (trajectory_zero _ _ _).symm ht

end Equation

end Uniformization

end FengWangKac.Boltzmann
