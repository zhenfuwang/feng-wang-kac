import FengWangKac.BoltzmannHSUuRate

/-! # Identification of the logarithmic collision rate with entropy production -/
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
theorem positive (h : S.Limit φ u) (ht : 0 ≤ t) : ∀ᵐ v ∂volume, 0 < u t v := by
  obtain ⟨c,hc,A,_,hl⟩ := h.fisher_solution.floor t ht
  filter_upwards [hl t ⟨ht,le_rfl⟩] with v hv
  exact (mul_pos hc (exp_pos _)).trans_le hv

theorem both_positive (W : Rate) (hf : ∀ᵐ v ∂volume, 0 < f v) :
    ∀ᵐ x ∂W.law, 0 < f (before x).1 ∧ 0 < f (before x).2 := by
  have hh := first_ae W hf
  filter_upwards [hh,W.exchange_preserving.quasiMeasurePreserving.ae hh] with x ha hb
  exact ⟨ha,hb⟩

def paired (f : Velocity → ℝ) (x : Event) :=
  logarithmic f f x + logarithmic f f (exchange x)

theorem paired_eq (f : Velocity → ℝ) (x : Event)
    (h₁ : 0 < f (before x).1) (h₂ : 0 < f (before x).2) :
    paired f x = (log (product f f (before x)) + 2) * difference f x := by
  have he : difference f (exchange x) = difference f x := by
    simp only [difference,after_exchange,before_exchange,product,Prod.fst_swap,Prod.snd_swap]
    ring
  rw [paired,logarithmic,logarithmic,he,before_exchange,entropySlope,entropySlope,
    product,log_mul h₁.ne' h₂.ne']
  simp only [Prod.fst_swap]
  ring

def physical (f : Velocity → ℝ) (x : Event) :=
  -(1/4:ℝ)*(paired f x + paired f (reversal x))

theorem paired_identity (W : Rate) (hf : ∀ᵐ v ∂volume, 0 < f v) :
    ∀ᵐ x ∂W.law, 0 ≤ physical f x ∧ charge f x = ENNReal.ofReal (physical f x) := by
  have hh := both_positive W hf
  filter_upwards [hh,W.reverse_preserving.quasiMeasurePreserving.ae hh] with x ha hb
  have hx : 0 < product f f (before x) := mul_pos ha.1 ha.2
  have hy : 0 < product f f (after x) := by
    rw [before_reverse] at hb
    exact mul_pos hb.1 hb.2
  have he : physical f x = 1/4 * ((product f f (after x) - product f f (before x)) *
      (log (product f f (after x)) - log (product f f (before x)))) := by
    rw [physical,paired_eq f x ha.1 ha.2,paired_eq f (reversal x) hb.1 hb.2,
      difference,difference,before_reverse,after_reverse]
    ring
  rw [he,charge,change_pos hy hx]
  refine ⟨mul_nonneg (by norm_num) ?_,?_⟩
  · rcases le_total (product f f (before x)) (product f f (after x)) with h|h
    · exact mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr (log_le_log hx h))
    exact mul_nonneg_of_nonpos_of_nonpos (sub_nonpos.mpr h) (sub_nonpos.mpr (log_le_log hy h))
  simp only [smoothChange,add_zero,mul_assoc]

theorem paired_integral (h : S.Limit φ u) (ht : 0 ≤ t) :
    Integrable (physical (u t)) (full b γ).law ∧
      (∫ x, physical (u t) x ∂(full b γ).law) = -rate b γ (u t) (u t) := by
  have hi := logarithmic_int h ht ht
  have he := (full b γ).exchange_preserving
  have hr := (full b γ).reverse_preserving
  have hj : Integrable (fun x => logarithmic (u t) (u t) (exchange x)) (full b γ).law :=
    (he.integrable_comp hi.aestronglyMeasurable).mpr hi
  have hp : Integrable (paired (u t)) (full b γ).law := hi.add hj
  have hq : Integrable (fun x => paired (u t) (reversal x)) (full b γ).law :=
    (hr.integrable_comp hp.aestronglyMeasurable).mpr hp
  refine ⟨(hp.add hq).const_mul _,?_⟩
  simp only [physical,integral_const_mul,integral_add hp hq,
    integral_preserving hr hp.aestronglyMeasurable]
  simp only [paired,integral_add hi hj,integral_preserving he hi.aestronglyMeasurable,rate]
  ring

theorem production_eq_rate (h : S.Limit φ u) (ht : 0 ≤ t) :
    rate b γ (u t) (u t) ≤ 0 ∧
      production b γ (u t) = ENNReal.ofReal (-rate b γ (u t) (u t)) := by
  obtain ⟨hi,he⟩ := paired_integral h ht
  have hp := paired_identity (full b γ) (positive h ht)
  have hn := hp.mono fun _ hx => hx.1
  constructor
  · exact neg_nonneg.mp (he ▸ integral_nonneg_of_ae hn)
  rw [← he,ofReal_integral_eq_lintegral_ofReal hi hn,production]
  exact lintegral_congr_ae (hp.mono fun _ hx => hx.2)

theorem production_finite (h : S.Limit φ u) (ht : 0 ≤ t) :
    production b γ (u t) < ⊤ := by
  rw [(production_eq_rate h ht).2]
  exact ENNReal.ofReal_lt_top

theorem rate_eq (h : S.Limit φ u) (ht : 0 ≤ t) :
    rate b γ (u t) (u t) = -(production b γ (u t)).toReal := by
  obtain ⟨ha,hb⟩ := production_eq_rate h ht
  rw [hb,ENNReal.toReal_ofReal (neg_nonneg.mpr ha),neg_neg]

theorem production_continuous (h : S.Limit φ u) :
    ContinuousOn (fun s => production b γ (u s)) (Ici 0) :=
  (ENNReal.continuous_ofReal.comp_continuousOn (diagonal_continuous h).neg).congr fun _ hs => (production_eq_rate h hs).2

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
