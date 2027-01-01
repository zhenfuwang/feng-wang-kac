import FengWangKac.BoltzmannSharpPeakSmall
import FengWangKac.BoltzmannBackwardWindow

/-! # Two-time comparison for the inverse power of the maximum -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace SharpPeak
open Fisher.LocalCap Nested.Endpoint.Polynomial
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
open Peaks Appendix.Regularized
variable {F B₀ : ℝ → ℝ}

theorem power (hp : 0 < p) (hx : 0 < x) (hy : y ≤ d*x^(1+p)-x^(1+q)) :
    0 < y*(-p)*x^(-p-1) - (p/2*x^(q-p)-p*d) := by
  have hi := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ x^(-p-1))
  rw [sub_mul,mul_assoc,← Real.rpow_add hx,← Real.rpow_add hx,
    show 1+p+(-p-1)=0 by ring,Real.rpow_zero,mul_one,show 1+q+(-p-1)=q-p by ring] at hi
  linarith only [mul_le_mul_of_nonneg_left hi hp.le,mul_pos hp (Real.rpow_pos_of_pos hx (q-p))]

theorem compare (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : 0 < p) (hF : ContinuousOn B₀ (Icc 0 T))
    (hd : ∀ t ∈ Icc 0 T, ∀ v, (∀ w, u t w ≤ u t v) →
      softQ b γ (u t) v ≤ G*(1+B₀ t)*(u t v)^(1+p) - (u t v)^(1+q)) :
    height (u 0)^(-p) + p/2 * (∫ r in (0:ℝ)..T, height (u r)^(q-p)) ≤
      height (u T)^(-p) + p*G * (∫ r in (0:ℝ)..T, 1+B₀ r) := by
  let H (t : ℝ) := height (u 0)^(-p) + p/2 * (∫ r in (0:ℝ)..t, height (u r)^(q-p)) -
    p*G * (∫ r in (0:ℝ)..t, 1+B₀ r)
  have hh := (height_continuous hu hb hγ).rpow_const
    (p := q-p) (fun r hr => Or.inl (height_pos (hu.slice r hr)).ne')
  have hj (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt H
      (p/2 * height (u t)^(q-p) - p*G*(1+B₀ t)) (Icc 0 T) t :=
    (((Fisher.Center.primitive hh ht).const_mul (p/2)).const_add _).sub
      ((Fisher.Center.primitive (continuousOn_const.add hF) ht).const_mul (p*G))
  obtain ⟨v,hv⟩ := Backward.maximum (hu.slice _ (right_mem_Icc.mpr hu.time))
  rw [hv]
  have hc : ContinuousOn H (Icc 0 T) := fun t ht => (hj t ht).continuousWithinAt
  obtain ⟨K,hK⟩ := isCompact_Icc.bddAbove_image hc
  have hh' (t : ℝ) (ht : t ∈ Icc 0 T) : H t ≤ K := hK ⟨t,ht,rfl⟩
  let F := fun t v => (u t v)^(-p) - H t
  have hf (t) (ht : t ∈ Icc 0 T) := (hu.slice t ht).density.pos
  have hg : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    ((joint hu).rpow_const (p := -p) (fun y hy => Or.inl (hf y.1 hy.1 y.2).ne')).sub
      (hc.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set Velocity)) (Icc 0 T)
          from fun _ hy => hy.1))
  have h₀ (w) : 0 ≤ F 0 w := by
    simp only [F,H,intervalIntegral.integral_same,mul_zero,add_zero,sub_zero]
    exact sub_nonneg.mpr (Real.rpow_le_rpow_of_nonpos (hu.initial.density.pos _)
      (dominates hu.initial w) (neg_nonpos.mpr hp.le))
  suffices H T ≤ u T v ^ (-p) from sub_le_iff_le_add.mp this
  by_contra! he
  obtain ⟨s,hs,w,_,hm⟩ := negative_minimum hg h₀ (Late.far hu hp hh')
    (right_mem_Icc.mpr hu.time) (sub_neg.mpr he)
  have hs' := Ioc_subset_Icc_self hs
  have hx := hf s hs' w
  have hm' (y) : u s y ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx (hf s hs' y) (neg_neg_of_pos hp)).mp
      ((sub_le_sub_iff_right (H s)).mp (hm s hs' y))
  have ht' := (time_within hu hb hγ hs' w).rpow_const (p := -p) (Or.inl hx.ne')
  have hm₀ := Decay.derivative_at_minimum (P := fun r => F r w) hs.1 hs.2
    (ht'.sub (hj s hs')) (fun r hr => hm r hr w)
  rw [height_eq (hu.slice _ hs') hm',mul_assoc p G _] at hm₀
  exact (power hp hx (hd s hs' w hm')).not_ge hm₀

end SharpPeak
end FengWangKac.Boltzmann.Continuation.Partial
