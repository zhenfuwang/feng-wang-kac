import FengWangKac.BoltzmannHSLpBounded
import FengWangKac.BoltzmannHSUjInverse

/-! # Backward propagation of large velocity maxima at the Fisher scaling -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Appendix.Regularized

theorem shifted_log (hu : LogSolution b γ u T c C a A L) (hs : s ∈ Icc 0 T) :
    LogSolution b γ (translateTime u s) (T-s) c C a A L := by
  have hs' (t : ℝ) (ht : t ∈ Icc 0 (T-s)) : s+t ∈ Icc 0 T :=
    Icc_subset_Icc hs.1 le_rfl (add_time ht)
  have hi (v : Velocity) := (restrict_solution hu hs).integrable v
  refine ⟨sub_nonneg.mpr hs.2,fun t ht => hu.slice _ (hs' t ht),?_,?_⟩
  · intro v
    have hh := (((hi v).symm.trans (hu.integrable v)).comp_add_left s)
    rwa [sub_self] at hh
  intro v t ht
  have ht' := hs' t ht
  have hj := (restrict_solution hu ht').integrable v
  unfold translateTime
  rw [add_zero,intervalIntegral.integral_comp_add_left (fun r => softQ b γ (u r) v),
    add_zero,hu.equation v s hs,hu.equation v (s+t) ht',add_assoc,
    intervalIntegral.integral_add_adjacent_intervals (hi v) ((hi v).symm.trans hj)]

theorem max_slope (hb : PowerAngles b β ν₀ (π/2) l D) (hγ : VerySoft γ)
    (hα : 0 < α) (he : γ + α = -2) (B : ℝ) :
    ∃ P > (0:ℝ), ∀ ⦃c C a A L : ℝ⦄ ⦃f : Velocity → ℝ⦄,
      LogSlice f c C a A L → Expected volume (fun w => f w^3) B →
      ∀ v, (∀ w, f w ≤ f v) → softQ b γ f v ≤ P * f v^(1+α) := by
  let H := 2 * ((∫ z, Critical.kernel γ 3 z) + B)
  have hp := b.second_pos
  refine ⟨2*b.betaTwo * (1+|H|),by positivity,?_⟩
  intro c C a A L f hf hB v hm
  have hv := hf.density.pos v
  have hl := Critical.cubic_loss hγ hα he hf.density hf.continuous hm hB v
  have hh : H ≤ 1+|H| := (le_abs_self _).trans (le_add_of_nonneg_left zero_le_one)
  refine (Critical.peak_drift hγ hb hf hm).trans ((mul_le_mul_of_nonneg_left
    (hl.trans (mul_le_mul_of_nonneg_left hh (by positivity))) (by positivity)).trans_eq ?_)
  rw [Real.rpow_add hv,Real.rpow_one]
  ring

theorem inverse_ceiling (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hα : 0 < α) (hP : 0 < P) (hi : ∀ w, u 0 w ≤ M)
    (hd : ∀ t ∈ Icc 0 T, ∀ v, (∀ w, u t w ≤ u t v) →
      softQ b γ (u t) v ≤ P * (u t v)^(1+α)) (v : Velocity) :
    M^(-α) ≤ (u T v)^(-α) + α*(P+1/2)*T := by
  let H (t : ℝ) := M^(-α) - α*(P+1/2)*t
  let F (t : ℝ) (w : Velocity) := (u t w)^(-α) - H t
  have hh (t) (ht : t ∈ Icc 0 T) : H t ≤ M^(-α) :=
    sub_le_self _ (mul_nonneg (by positivity) ht.1)
  have hc : ContinuousOn H (Icc 0 T) := by unfold H; fun_prop
  have hf (t) (ht : t ∈ Icc 0 T) := (hu.slice t ht).density.pos
  have hg : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    ((joint hu).rpow_const (p := -α) (fun y hy => Or.inl (hf y.1 hy.1 y.2).ne')).sub
      (hc.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set Velocity)) (Icc 0 T)
          from fun _ hy => hy.1))
  have h₀ (w) : 0 ≤ F 0 w := sub_nonneg.mpr ((hh 0 (left_mem_Icc.mpr hu.time)).trans
    (Real.rpow_le_rpow_of_nonpos (hu.initial.density.pos _) (hi w) (neg_nonpos.mpr hα.le)))
  by_contra! he
  have hz : F T v < 0 := sub_neg.mpr (lt_sub_iff_add_lt.mpr he)
  obtain ⟨s,hs,w,_,hm⟩ := negative_minimum hg h₀ (Late.far hu hα hh)
    (right_mem_Icc.mpr hu.time) hz
  have hs' := Ioc_subset_Icc_self hs
  have hx := hf s hs' w
  have hm' (y) : u s y ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx (hf s hs' y) (neg_neg_of_pos hα)).mp
      ((sub_le_sub_iff_right (H s)).mp (hm s hs' y))
  have hh' : HasDerivWithinAt H (α*(1/2-(P+1))) (Icc 0 T) s := by
    have hh₀ := ((hasDerivWithinAt_id s (Icc 0 T)).const_mul
      (α*(P+1/2))).const_sub (M^(-α))
    convert hh₀ using 1
    ring
  have ht' := (time_within hu hb hγ hs' w).rpow_const (p := -α) (Or.inl hx.ne')
  have hm₀ := Decay.derivative_at_minimum (P := fun r => F r w) hs.1 hs.2
    (ht'.sub hh') (fun r hr => hm r hr w)
  exact (Late.inverse_slope hα hx (d := P+1)
    (by rw [add_sub_cancel_right];exact hd s hs' w hm')).not_ge hm₀

end Continuation.Viscosity
end FengWangKac.Boltzmann
