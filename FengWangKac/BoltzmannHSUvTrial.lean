import FengWangKac.BoltzmannHSUvDual

/-! # Saturation of the dual formula with a controlled cutoff sequence -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
open Viscosity
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
variable {z : Event} {H : Event → ℝ} {R₀ : ℕ → Rate}
open Viscosity.StrongLimit

def trial (b : Angular) (γ : ℝ) (n : ℕ) (f : Velocity → ℝ) :=
  observable (cutoff b γ (fraction n)) (exactTest f n)

def score (b : Angular) (γ : ℝ) (n : ℕ) (f : Velocity → ℝ) :=
  (1/2:ℝ) * ∫ p, product f f p * trial b γ n f p

theorem trial_rate (hb : b.Folded) (hγ : VerySoft γ) (n : ℕ) :
    (cutoff b γ (fraction n)).pair.Bounded (frequencyBound b γ (fraction n)) :=
  cutoff_frequency hb hγ.nonpos (fraction_range n).1
    ((fraction_range n).2.trans (by linarith [Real.two_le_pi]))

theorem trial_test (hb : b.Folded) (hγ : VerySoft γ) (n : ℕ) (hf : Measurable f) :
    Test (trial b γ n f) (frequencyBound b γ (fraction n) * ((n:ℝ) + (exp n + 1))) :=
  (exactTest_test hf n).observable (trial_rate hb hγ n)

theorem approximation_limit (hb : b.Folded) (γ : ℝ) (hp : ∀ᵐ v ∂volume, 0 < f v) :
    ∀ᵐ x ∂events, Tendsto (fun n => approximation (cutoff b γ (fraction n)) n f x) atTop
      (𝓝 (full b γ x * physical f x)) := by
  have h₀ : Tendsto fraction atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨fraction_limit,Eventually.of_forall fun n => (fraction_range n).1⟩
  filter_upwards [physical_eq hp] with x hx
  obtain ⟨m,hm⟩ := exists_nat_ge |signedLog f x|
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h₀.eventually (eventually_full hb γ x),eventually_ge_atTop m] with n hn hn'
  have he : |signedLog f x| ≤ (n:ℝ) := hm.trans (Nat.cast_le.mpr hn')
  rw [approximation,hn,symmetric_exact _ hx.1 hx.2.1 he,hx.2.2]

theorem physical_integral (h : S.Limit φ u) (ht : 0 ≤ t) :
    Integrable (fun x => full b γ x * physical (u t) x) events ∧
    (∫ x, full b γ x * physical (u t) x ∂events) =
      (Viscosity.production b γ (u t)).toReal := by
  obtain ⟨hi,he⟩ := paired_integral h ht
  have hj : (∫ x, physical (u t) x ∂(full b γ).law) =
      ∫ x, full b γ x * physical (u t) x ∂events := (full b γ).pair.law_integral _
  refine ⟨(full b γ).pair.law_integrable.mp hi,?_⟩
  rw [← hj,he,StrongLimit.rate_eq h ht,neg_neg]

theorem score_bounds (h : S.Limit φ u) (ht : 0 ≤ t) (n : ℕ) :
    0 ≤ score b γ n (u t) ∧ score b γ n (u t) ≤ (Viscosity.production b γ (u t)).toReal := by
  obtain ⟨hi,he⟩ := physical_integral h ht
  obtain ⟨hj,hq⟩ := symmetric_integral (h.density t ht)
    (trial_rate S.base.folded S.soft n) n
  have hp := approximation_bounds (StrongLimit.positive h ht) (cutoff_le b γ (fraction n)) n
  exact ⟨(integral_nonneg_of_ae (hp.mono fun _ hx => hx.1)).trans_eq hq,
    hq.ge.trans ((integral_mono_ae hj hi (hp.mono fun _ hx => hx.2)).trans_eq he)⟩

theorem saturation (h : S.Limit φ u) (ht : 0 ≤ t) :
    Tendsto (fun n => score b γ n (u t)) atTop (𝓝 (Viscosity.production b γ (u t)).toReal) := by
  have hh (n) := symmetric_integral (h.density t ht) (trial_rate S.base.folded S.soft n) n
  obtain ⟨hi,he⟩ := physical_integral h ht
  have hd := approximation_limit S.base.folded γ (StrongLimit.positive h ht)
  rw [← he]
  refine Tendsto.congr' (Eventually.of_forall fun n => (hh n).2)
    (tendsto_integral_of_dominated_convergence _ (fun n => (hh n).1.aestronglyMeasurable)
      hi ?_ hd)
  intro n
  filter_upwards [approximation_bounds (StrongLimit.positive h ht) (cutoff_le b γ (fraction n)) n]
    with x hx
  exact (Real.norm_of_nonneg hx.1).trans_le hx.2

end FengWangKac.Boltzmann.Continuation.PairLimit
