import FengWangKac.BoltzmannHSUjInverse
import FengWangKac.BoltzmannHSEoDrift

/-! # A local-in-time inverse power comparison under supercritical drift -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
open Fisher.LocalCap

variable {Λ : ℝ}
variable {W : ℝ → ℝ} {paths : ℕ → ℝ → Velocity → ℝ}
variable {H J : ℝ → ℝ} {d₁ d₂ P₀ : ℝ} {E : Set ℝ}
variable {t : ℝ}
open Appendix.Regularized

theorem power_slope (hp : 0 < p) (hq : p < q) (hX : 0 < X) (hx : X ≤ x)
    (hy : y ≤ d*x^(1+p)-x^(1+q)) (hk : k < p) :
    0 < y*(-p)*x^(-p-1) - (k*X^(q-p)-p*d) := by
  have hx' := hX.trans_le hx
  have hi := mul_le_mul_of_nonneg_right hy (by positivity : 0 ≤ x^(-p-1))
  rw [sub_mul,mul_assoc,← Real.rpow_add hx',← Real.rpow_add hx',
    show 1+p+(-p-1)=0 by ring,Real.rpow_zero,mul_one,show 1+q+(-p-1)=q-p by ring] at hi
  have hr := Real.rpow_le_rpow hX.le hx (sub_nonneg.mpr hq.le)
  have hs := mul_lt_mul_of_pos_right hk (Real.rpow_pos_of_pos hX (q-p))
  linarith only [hs,mul_le_mul_of_nonneg_left hi hp.le,mul_le_mul_of_nonneg_left hr hp.le]

theorem inverse_bound (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : 0 < p) (hq : p < q) (hk : k < p) (hX : 0 < X)
    (hc : ContinuousOn H (Icc 0 T)) (hi : H 0 ≤ 0)
    (hH : ∀ t ∈ Icc 0 T, H t ≤ X^(-p))
    (hd : ∀ t ∈ Icc 0 T, 0 < H t → ∃ d,
      HasDerivWithinAt H (k*X^(q-p)-p*d) (Icc 0 T) t ∧
      ∀ v, (∀ w, u t w ≤ u t v) → X ≤ u t v →
        softQ b γ (u t) v ≤ d*(u t v)^(1+p) - (u t v)^(1+q)) :
    ∀ t ∈ Icc 0 T, ∀ v, H t ≤ (u t v)^(-p) := by
  let F := fun t v => (u t v)^(-p) - H t
  have hf (t) (ht : t ∈ Icc 0 T) := (hu.slice t ht).density.pos
  have hg : ContinuousOn (Function.uncurry F) (Icc 0 T ×ˢ (univ : Set Velocity)) :=
    ((joint hu).rpow_const (p := -p) (fun y hy => Or.inl (hf y.1 hy.1 y.2).ne')).sub
      (hc.comp continuous_fst.continuousOn
        (show MapsTo Prod.fst (Icc 0 T ×ˢ (univ : Set Velocity)) (Icc 0 T)
          from fun _ hy => hy.1))
  have h₀ (w) : 0 ≤ F 0 w :=
    sub_nonneg.mpr (hi.trans (Real.rpow_nonneg (hu.initial.density.pos _).le _))
  intro t ht v
  by_contra! he
  obtain ⟨s,hs,w,hw,hm⟩ := negative_minimum hg h₀ (Late.far hu hp hH) ht (sub_neg.mpr he)
  have hs' := Ioc_subset_Icc_self hs
  have hx := hf s hs' w
  have hw' : (u s w)^(-p) < H s := sub_neg.mp hw
  have hX' : X ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx hX (neg_neg_of_pos hp)).mp (hw'.le.trans (hH s hs'))
  have hm' (y) : u s y ≤ u s w :=
    (Real.rpow_le_rpow_iff_of_neg hx (hf s hs' y) (neg_neg_of_pos hp)).mp
      ((sub_le_sub_iff_right (H s)).mp (hm s hs' y))
  obtain ⟨d,hd',hh⟩ := hd s hs' ((Real.rpow_pos_of_pos hx _).trans hw')
  have ht' := (time_within hu hb hγ hs' w).rpow_const (p := -p) (Or.inl hx.ne')
  have hm₀ := Decay.derivative_at_minimum (P := fun r => F r w) hs.1 hs.2
    (ht'.sub hd') (fun r hr => hm r hr w)
  exact (power_slope hp hq hX hX' (hh w hm' hX') hk).not_ge hm₀

end FengWangKac.Boltzmann.Continuation.Partial
