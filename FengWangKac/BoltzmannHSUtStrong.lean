import FengWangKac.BoltzmannHSUtFlux

/-! # A continuously differentiable path in velocity L¹ -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
theorem subinterval (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    Integrable (fun z : ℝ × Velocity => flux b γ (u z.1) z.2)
      ((volume.restrict (Ioc s t)).prod volume) := by
  have hi := h.spacetime (hs.trans ht)
  rw [Measure.restrict_prod_eq_prod_univ] at hi ⊢
  exact hi.mono_measure (Measure.restrict_mono (Set.prod_mono
    (Ioc_subset_Ioc hs le_rfl) Subset.rfl) le_rfl)

theorem mild_sub (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) :
    ∀ᵐ v : Velocity ∂volume, u t v - u s v = ∫ r in Ioc s t, flux b γ (u r) v := by
  filter_upwards [h.mild hs,h.mild (hs.trans ht),(h.spacetime hs).prod_left_ae,
    (subinterval h hs ht).prod_left_ae] with v hv hv' hi hi'
  have hi₁ : IntervalIntegrable (fun r => flux b γ (u r) v) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs).mpr hi
  have hi₂ : IntervalIntegrable (fun r => flux b γ (u r) v) volume s t :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr hi'
  have he := intervalIntegral.integral_add_adjacent_intervals hi₁ hi₂
  rw [intervalIntegral.integral_of_le hs,intervalIntegral.integral_of_le ht,
    intervalIntegral.integral_of_le (hs.trans ht)] at he
  rw [hv,hv',← he]
  ring

theorem remainder (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t) (hg : Integrable g)
    (he : ∀ r ∈ Ioc s t, velocityL1 (flux b γ (u r)) g ≤ ε) :
    ‖embed (u t) - embed (u s) - (t-s) • embed g‖ ≤ ε * (t-s) := by
  let F := fun z : ℝ × Velocity => flux b γ (u z.1) z.2 - g z.2
  have hi : Integrable F ((volume.restrict (Ioc s t)).prod volume) :=
    (subinterval h hs ht).sub (hg.comp_snd _)
  have hj : ∀ᵐ v : Velocity ∂volume,
      (embed (u t) - embed (u s) - (t-s) • embed g) v =
        ∫ r in Ioc s t, F (r,v) := by
    filter_upwards [Lp.coeFn_sub (embed (u t) - embed (u s)) ((t-s) • embed g),
      Lp.coeFn_sub (embed (u t)) (embed (u s)),Lp.coeFn_smul (t-s) (embed g),ae_embed hg,
      ae_embed (h.density t (hs.trans ht)).integrable,ae_embed (h.density s hs).integrable,
      mild_sub h hs ht,(subinterval h hs ht).prod_left_ae] with v h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
    dsimp only [F]
    rw [h₁,Pi.sub_apply,h₂,h₃,Pi.sub_apply,Pi.smul_apply,h₄,h₅,h₆,h₇,
      integral_sub h₈ (integrableOn_const (C := g v) (measure_Ioc_lt_top.ne)),setIntegral_const,volume_real_Ioc_of_le ht]
  have hj' : (fun v => ‖(embed (u t) - embed (u s) - (t-s) • embed g) v‖)
      =ᵐ[volume] fun v => ‖∫ r in Ioc s t, F (r,v)‖ := hj.mono fun _ hv => congrArg norm hv
  rw [L1.norm_eq_integral_norm,integral_congr_ae hj']
  have hh := integral_mono hi.integral_prod_right.norm hi.norm.integral_prod_right
    (fun _ => norm_integral_le_integral_norm _)
  refine hh.trans ?_
  rw [← integral_prod_symm _ hi.norm,integral_prod _ hi.norm]
  refine (integral_mono_ae hi.norm.integral_prod_left (integrableOn_const (C := ε) (measure_Ioc_lt_top.ne)) ?_).trans_eq
    (by rw [setIntegral_const,volume_real_Ioc_of_le ht,smul_eq_mul,mul_comm])
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
  simpa only [F,Real.norm_eq_abs,velocityL1] using he r hr

theorem derivative (h : S.Limit φ u) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun r => embed (u r)) (embed (flux b γ (u t))) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hf := flux_integrable (h.difference_integrable ht)
  have hu := (flux_zero h ht).eventually (gt_mem_nhds hε)
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp hu
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (ball_mem_nhds t hδ)] with s hs hs'
  rw [mem_ball,Real.dist_eq,abs_lt] at hs'
  rw [Real.norm_eq_abs]
  rcases le_total t s with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    exact remainder h ht h' hf fun r hr => le_of_lt (hb
      ⟨by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2],
       ht.trans hr.1.le⟩)
  rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr h'),← norm_neg,neg_sub,← neg_sub t s,neg_smul]
  rw [← neg_sub (embed (u t)) (embed (u s)),neg_sub_neg]
  exact remainder h hs h' hf fun r hr => le_of_lt (hb
    ⟨by rw [mem_ball,Real.dist_eq,abs_lt]; constructor <;> linarith [hr.1,hr.2],
      (show 0 ≤ s from hs).trans hr.1.le⟩)

theorem differentiable (h : S.Limit φ u) : ContDiffOn ℝ 1 (fun r => embed (u r)) (Ici 0) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Ici _)]
  refine ⟨fun _ ht => (derivative h ht).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact (flux_continuous h).congr fun t ht =>
    (derivative h ht).derivWithin (uniqueDiffOn_Ici _ t ht)

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
