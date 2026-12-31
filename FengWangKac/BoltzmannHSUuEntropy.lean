import FengWangKac.BoltzmannHSUuTangent

/-! # Continuous differentiability of physical entropy at all times -/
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
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
theorem rate_integrable (h : S.Limit φ u) (ha : 0 ≤ a) (hs : 0 ≤ s) (ht : s ≤ t) :
    IntegrableOn (fun r => rate b γ (u a) (u r)) (Ioc s t) := by
  have hc : ContinuousOn (fun r => rate b γ (u a) (u r)) (Icc s t) :=
    (fixed_continuous h ha).mono (fun _ hx => hs.trans hx.1)
  exact (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mp
    (hc.intervalIntegrable_of_Icc ht)

theorem entropy_error (h : S.Limit φ u) (hs : 0 ≤ s) (ht : s ≤ t)
    (hm : ∀ a ∈ Icc s t, ∀ r ∈ Ioc s t, |rate b γ (u a) (u r) - m| ≤ ε) :
    |boltzmannEntropy (u t) - boltzmannEntropy (u s) - (t-s)*m| ≤ ε*(t-s) := by
  obtain ⟨hl,hu⟩ := squeeze_entropy h hs ht
  have h₁ : (∫ r in Ioc s t, m-ε) ≤ ∫ r in Ioc s t, rate b γ (u s) (u r) := by
    refine integral_mono_ae (integrableOn_const measure_Ioc_lt_top.ne)
      (rate_integrable h hs hs ht) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    linarith only [(abs_le.mp (hm s ⟨le_rfl,ht⟩ r hr)).1]
  have h₂ : (∫ r in Ioc s t, rate b γ (u t) (u r)) ≤ ∫ _r in Ioc s t, m+ε := by
    refine integral_mono_ae (rate_integrable h (hs.trans ht) hs ht)
      (integrableOn_const measure_Ioc_lt_top.ne) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    linarith only [(abs_le.mp (hm t ⟨ht,le_rfl⟩ r hr)).2]
  rw [setIntegral_const,volume_real_Ioc_of_le ht,smul_eq_mul] at h₁ h₂
  exact abs_le.mpr ⟨by linarith only [hl,h₁],by linarith only [hu,h₂]⟩

theorem rate_derivative (h : S.Limit φ u) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => boltzmannEntropy (u s))
      (rate b γ (u t) (u t)) (Ici 0) t := by
  rw [hasDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro ε hε
  have hu := (rate_continuous h (t,t) ⟨ht,ht⟩).tendsto
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp
    (hu (ball_mem_nhds _ hε))
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds t hδ)]
    with s hs hs'
  have hx : 0 ≤ s := hs
  rw [mem_ball,Real.dist_eq,abs_lt] at hs'
  rw [Real.norm_eq_abs,Real.norm_eq_abs,smul_eq_mul]
  have hq (a r : ℝ) (ha : 0 ≤ a) (hr : 0 ≤ r) (ha' : |a-t| < δ) (hr' : |r-t| < δ) :
      |rate b γ (u a) (u r) - rate b γ (u t) (u t)| ≤ ε := by
    rw [← Real.dist_eq]
    refine le_of_lt (hb (a := (a,r)) ⟨?_,ha,hr⟩)
    simpa only [mem_ball,Prod.dist_eq,Real.dist_eq] using max_lt ha' hr'
  rcases le_total t s with h'|h'
  · rw [abs_of_nonneg (sub_nonneg.mpr h')]
    refine entropy_error h ht h' (fun a ha r hr => hq a r (ht.trans ha.1)
      (ht.trans hr.1.le) ?_ ?_) <;> rw [abs_lt] <;>
      constructor <;> linarith [ha.1,ha.2,hr.1,hr.2]
  rw [abs_sub_comm s t,abs_of_nonneg (sub_nonneg.mpr h'),← abs_neg,
    show -(boltzmannEntropy (u s) - boltzmannEntropy (u t) - (s-t)*rate b γ (u t) (u t)) =
      boltzmannEntropy (u t) - boltzmannEntropy (u s) - (t-s)*rate b γ (u t) (u t) by ring]
  refine entropy_error h hx h' (fun a ha r hr => hq a r (hx.trans ha.1)
    (hx.trans hr.1.le) ?_ ?_) <;> rw [abs_lt] <;>
    constructor <;> linarith [ha.1,ha.2,hr.1,hr.2]

theorem entropy_derivative (h : S.Limit φ u) (ht : 0 ≤ t) :
    HasDerivWithinAt (fun s => boltzmannEntropy (u s))
      (-(production b γ (u t)).toReal) (Ici 0) t := by
  rw [← rate_eq h ht]
  exact rate_derivative h ht

theorem entropy_c1 (h : S.Limit φ u) :
    ContDiffOn ℝ 1 (fun s => boltzmannEntropy (u s)) (Ici 0) := by
  rw [show (1 : WithTop ℕ∞) = 0+1 by simp,contDiffOn_succ_iff_derivWithin
    (uniqueDiffOn_Ici _)]
  refine ⟨fun _ ht => (rate_derivative h ht).differentiableWithinAt,by simp,?_⟩
  rw [contDiffOn_zero]
  exact (diagonal_continuous h).congr fun t ht =>
    (rate_derivative h ht).derivWithin (uniqueDiffOn_Ici _ t ht)

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
