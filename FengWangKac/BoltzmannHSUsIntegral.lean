import FengWangKac.BoltzmannHSUsHeight

/-! # Integrating the peak drift with a quadratic dissipation budget -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial.Peaks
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
variable {fees : ℕ → ℝ → ℝ} {F : Finset ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
open Viscosity
variable {Y₀ κ : ℝ}
open Appendix.Regularized

theorem compare (hu : LogSolution b γ u T c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : 0 < p) (hq : p < q)
    (hd : ∀ t ∈ Icc 0 T, Drift b γ p q G 0 (u t))
    (v : Velocity) :
    p/2 * (∫ r in (0:ℝ)..T, height (u r) ^ (q-p)) ≤
      u T v ^ (-p) + p*G * action b γ u T := by
  let H (t : ℝ) := p/2 * (∫ r in (0:ℝ)..t, height (u r) ^ (q-p)) - p*G*action b γ u t
  have hh := (height_continuous hu hb hγ).rpow_const
    (p := q-p) (fun _ _ => Or.inr (sub_nonneg.mpr hq.le))
  have hj (t) (ht : t ∈ Icc 0 T) : HasDerivWithinAt H
      (p/2 * height (u t)^(q-p) - p*G*(1+Fisher.Center.diss b γ (u t))) (Icc 0 T) t :=
    ((Fisher.Center.primitive hh ht).const_mul (p/2)).sub
      ((action_derivative hu hb hγ ht).const_mul (p*G))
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
    simp only [F,H,action,intervalIntegral.integral_same,zero_add,mul_zero,sub_zero]
    exact Real.rpow_nonneg (hu.initial.density.pos _).le _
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
  exact (power_slope hp hq hx le_rfl (hd s hs' w hm' hx.le) (half_lt_self hp)).not_ge hm₀

end FengWangKac.Boltzmann.Continuation.Partial.Peaks
