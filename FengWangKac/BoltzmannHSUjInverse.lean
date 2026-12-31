import FengWangKac.BoltzmannCriticalBarrier

/-! # An inverse-height barrier for selecting bounded late time slices -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w z : Velocity}
variable {P : Velocity →L[ℝ] Velocity →L[ℝ] ℝ}
variable {ι : Type*} {b : Angular} {β : ℝ → ℝ}
variable {u q : ℝ → Velocity → ℝ} {h : Velocity → ℝ}
variable {x y p : Velocity} {L' C' A' a' c' K' α θ Λ U : ℝ}
variable {seq seq' : ℕ → Velocity → ℝ} {H : ℝ → ℝ} {times : ℕ → ℝ}
variable {n k j : ℕ} {p₀ p₁ p₂ : Pair} {σ : Direction} {W : Rate} {e : Direction}
variable {X Y x₀ x₁ x₂ y₀ y₁ y₂ z₀ z₁ s₀ s₁ m q₀ a₀ b₀ d₀ : ℝ} {x₃ : Spin}
variable {F G : Pair → ℝ} {H₀ : Event → ℝ} {S : Set Velocity} {μ : Measure Velocity}
variable {t ρ η κ μ₀ χ ζ τ₀ θ₀ θ₁ a₁ δ₀ δ₁ e₀ e₁ : ℝ}
namespace Late
open Critical
variable {γ₀ γ₁ γ₂ : ℝ}

open Appendix.Regularized

theorem far (hu : LogSolution b γ u T c C a A L)
    (ha : 0 < α) (hh : ∀ t ∈ Icc 0 T, H t ≤ X) :
    FarNonnegative (fun t v => (u t v)^(-α) - H t) T := by
  have h₀ : 0 < 1 + |X| := by positivity
  let δ := (1 + |X|)^(-α)⁻¹
  have hδ : 0 < δ := Real.rpow_pos_of_pos h₀ _
  intro ε hε
  refine ⟨firstPrice C a L 8 / δ, fun t ht v hv => ?_⟩
  have hf := hu.slice t ht
  have hp := hf.density.pos v
  have hv' := (slice_first hf 8).value v
  rw [Real.norm_eq_abs,abs_of_pos hp] at hv'
  have hd := hv'.trans (tail_small (slice_first hf 8).nonneg hδ hv)
  have hi := Real.rpow_le_rpow_of_nonpos hp hd (neg_nonpos.mpr ha.le)
  rw [show δ = (1 + |X|)^(-α)⁻¹ from rfl,Real.rpow_inv_rpow h₀.le (neg_neg_of_pos ha).ne] at hi
  linarith only [hh t ht,hε,le_abs_self X,hi]

theorem inverse_slope (ha : 0 < α) (hx : 0 < X)
    (hq : Y ≤ (d-1)*X^(1+α)) :
    0 < Y*(-α)*X^(-α-1) - α*(1/2-d) := by
  have hi := mul_le_mul_of_nonneg_right hq (by positivity : 0 ≤ X^(-α-1))
  rw [mul_assoc,← Real.rpow_add hx,show 1+α+(-α-1) = 0 by ring,Real.rpow_zero,mul_one] at hi
  linarith only [ha,mul_le_mul_of_nonneg_left hi ha.le]

theorem bounded_slice (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (ha : 0 < α) (hM : 0 < M) (hR : 0 ≤ R)
    (hh : ∀ t ∈ Icc 0 T, H t ≤ X)
    (hh' : ∀ t ∈ Icc 0 T, t ≤ τ → H t ≤ R)
    (he : M^(-α)+R < H T) (hi : H 0 = 0)
    (hT : τ < T)
    (hd : ∀ t ∈ Icc 0 T, ∃ d, HasDerivWithinAt H (α*(1/2-d)) (Icc 0 T) t ∧
      ∀ v, (∀ w, u t w ≤ u t v) → M ≤ u t v →
        softQ b γ (u t) v ≤ (d-1)*(u t v)^(1+α)) :
    ∃ s ∈ Ioc τ T, ∀ w, u s w ≤ M := by
  by_cases h : ∀ w, u T w ≤ M
  · exact ⟨T,⟨hT,le_rfl⟩,h⟩
  push Not at h
  obtain ⟨v,hv⟩ := h
  let F := fun t w => (u t w)^(-α) - H t
  have hc : ContinuousOn H (Icc 0 T) := by
    intro t ht
    obtain ⟨_,ht',_⟩ := hd t ht
    exact ht'.continuousWithinAt
  have hf (t) (ht : t ∈ Icc 0 T) := (hu.slice t ht).density.pos
  have hg : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    ((joint hu).rpow_const (p := -α) (fun y hy => Or.inl (hf y.1 hy.1 y.2).ne')).sub
      (hc.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set Velocity)) (Icc 0 T)
          from fun _ hy => hy.1))
  have h₀ (w) : 0 ≤ F 0 w := by
    rw [show F 0 w = (u 0 w)^(-α) - H 0 from rfl,hi,sub_zero]
    exact Real.rpow_nonneg (hu.initial.density.pos _).le _
  have hz : F T v < -R := by
    unfold F
    linarith only [Real.rpow_le_rpow_of_nonpos hM hv.le (neg_nonpos.mpr ha.le),he]
  have ht := right_mem_Icc.mpr hu.time
  obtain ⟨s,hs,w,_,hm⟩ := negative_minimum hg h₀ (far hu ha hh) ht
    (hz.trans_le (neg_nonpos.mpr hR))
  have hs' := Ioc_subset_Icc_self hs
  have hx := hf s hs' w
  have hτ : τ < s := by
    by_contra! hs₀
    have hj := (hm T ht v).trans_lt hz
    unfold F at hj
    linarith only [hh' s hs' hs₀,hj,Real.rpow_nonneg hx.le (-α)]
  have hm' (y) : u s y ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx (hf s hs' y) (neg_neg_of_pos ha)).mp
      ((sub_le_sub_iff_right (H s)).mp (hm s hs' y))
  refine ⟨s,⟨hτ,hs.2⟩,fun y => (hm' y).trans ?_⟩
  by_contra! hh₀
  obtain ⟨d,hd',hq⟩ := hd s hs'
  have ht' := (time_within hu hb hγ hs' w).rpow_const (p := -α) (Or.inl hx.ne')
  have hm₀ := Decay.derivative_at_minimum (P := fun r => F r w) hs.1 hs.2
    (ht'.sub hd') (fun r hr => hm r hr w)
  exact (inverse_slope ha hx (hq w hm' hh₀.le)).not_ge hm₀

end Late
end Continuation
end FengWangKac.Boltzmann
