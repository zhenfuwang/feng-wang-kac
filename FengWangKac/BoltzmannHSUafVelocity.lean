import FengWangKac.BoltzmannHSUafEvents
import FengWangKac.BoltzmannAppendixSign

/-! # Strong convergence of the actual time derivatives of regular approximations -/
noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal Topology InnerProductSpace

namespace FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
open Fisher Fisher.Temporal JointEntropyPair Sharp Sums Appendix LongTime
open Appendix.ClassicalUpgrade

variable {c C a A L B K M R U T t s d δ ε τ γ l D ν₀ κ η ρ θ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n m r k j : ℕ} {φ : ℕ → ℕ} {S : Scheme b γ f}
variable {W W' : Rate} {V : Configuration n} {F G : Configuration n → ℝ}
variable {p : Pair} {x : Event} {Z : ℝ → ℝ}
variable {I J : ℝ} {X : Spin}
variable {y z y₀ z₀ a₁ a₂ a₃ a₄ P E U₀ c₀ C₀ a₀ A₀ L₀ : ℝ}
variable {q h j₀ : Velocity → ℝ}



open StrongLimit
variable {b' : Angular} {se : ℕ → Velocity → ℝ} {W₁ W₂ : Rate}

theorem soft_meas (b : Angular) (γ : ℝ) (hm : Measurable f) :
    Measurable (softQ b γ f) := (measurable_angularProjection hm _).mul hm

theorem soft_int (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (softQ b γ f) := by
  have hh := gaussian_integrable_velocity (half_pos (half_pos hf.bounds.decay))
  exact (hh.const_mul (fluxConstant L C a b)).mono'
    (soft_meas _ _ hf.continuous.measurable).aestronglyMeasurable
    (ae_of_all _ (soft_majorant hf hb hγ))

theorem flux_meas (b : Angular) (γ : ℝ) (hm : Measurable f) : Measurable (flux b γ f) :=
  by
    have hh := (full b γ).measurable.mul (difference_meas hm)
    exact ((hh.stronglyMeasurable.integral_prod_right' (ν := surface)).integral_prod_right'
      (ν := volume)).measurable

theorem soft_formula (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hi : Integrable (difference f) (full b γ).law)
    (hm : Measurable ψ) (hu : ∀ v, ‖ψ v‖ ≤ 1) :
    (∫ v, ψ v * softQ b γ f v) =
      ∫ x, ψ (before x).1 * signed (full b γ) f x ∂events := by
  have hd : Density f :=
    ⟨hf.continuous.measurable,fun v => (hf.density.pos v).le,hf.density.integrable,hf.density.mass⟩
  have hp : QuadraticTest ψ 1 :=
    ⟨hm,zero_le_one,fun v => (hu v).trans (by rw [one_mul]; exact linearEnergy_one v)⟩
  rw [tendsto_nhds_unique (hp.cut_limit hf hb hγ) (flux_test_limit hd hb hi hm hu),
    flux_eq,collision_test hi hm hu]
  exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)

theorem soft_distance (hf : LogSlice f c C a A L) (hg : Measurable g)
    (hb : b'.Folded) (hκ : VerySoft κ)
    (hi : Integrable (difference f) (full b' κ).law)
    (hj : Integrable (difference g) (full b γ).law) :
    velocityL1 (softQ b' κ f) (flux b γ g) ≤ eventGap (full b' κ) (full b γ) f g := by
  let ψ (v : Velocity) := signum (softQ b' κ f v - flux b γ g v)
  have hm : Measurable ψ :=
    signum_measurable.comp ((soft_meas _ _ hf.continuous.measurable).sub (flux_meas b γ hg))
  have hp : ∀ v, ‖ψ v‖ ≤ 1 := fun _ => signum_bound _
  have hu : Measurable (fun x : Event => ψ (before x).1) := hm.comp measurable_fst.fst
  have hy : ∀ x : Event, ‖ψ (before x).1‖ ≤ 1 := fun _ => hp _
  have ha := (soft_int hf hb hκ).bdd_mul hm.aestronglyMeasurable ⟨1,hp⟩
  have hb' := (flux_integrable hj).bdd_mul hm.aestronglyMeasurable ⟨1,hp⟩
  have he := (signed_integrable hi).bdd_mul hu.aestronglyMeasurable ⟨1,hy⟩
  have he' := (signed_integrable hj).bdd_mul hu.aestronglyMeasurable ⟨1,hy⟩
  have hq : velocityL1 (softQ b' κ f) (flux b γ g) =
      (∫ v, ψ v * softQ b' κ f v) - ∫ v, ψ v * flux b γ g v := by
    rw [← integral_sub ha hb']
    exact integral_congr_ae (ae_of_all _ fun _ => by dsimp only; rw [← mul_sub]; exact (signum_mul _).symm)
  have hr : (∫ v, ψ v * flux b γ g v) =
      ∫ x, ψ (before x).1 * signed (full b γ) g x ∂events := by
    rw [flux_eq,collision_test hj hm hp]
    exact integral_congr_ae (ae_of_all _ fun _ => mul_left_comm _ _ _)
  rw [hq,soft_formula hf hb hκ hi hm hp,hr,← integral_sub he he']
  refine integral_mono (he.sub he') (gap_integrable hi hj) (fun x => ?_)
  simp only [← mul_sub]
  refine (le_abs_self _).trans ?_
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) (by rw [← Real.norm_eq_abs]; exact hp _)

theorem velocity_converges (H : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun n => velocityL1 (softQ (S.law (φ n)) (exponent γ (φ n)) (S.path (φ n) t))
      (flux b γ (u t))) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (event_converges H ht)
    (Eventually.of_forall fun _ => integral_nonneg (fun _ => abs_nonneg _))
    (Eventually.of_forall fun n => ?_)
  obtain ⟨_,_,_,_,_,hf⟩ := S.slice (φ n) ht
  have hκ := S.kinetic (φ n)
  have hb := S.first_law (φ n)
  exact soft_distance hf (H.density t ht).measurable hb.folded hκ
    ((path_control S ht hκ (φ n)).integrable hb) (H.difference_integrable ht)

end FengWangKac.Boltzmann.Continuation.Viscosity.TimeScore
