import FengWangKac.BoltzmannLongEntropyTest

/-! # Collision reversal and exact identification of full entropy dissipation -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace LongTime
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}

theorem cut_dissipation (hf : LogSlice f c C a A L) (he : GoodCut b ε) (hγ : VerySoft γ) :
    let W := cutoff b γ ε
    Integrable (dissipationDensity f) W.law ∧
    (∫ x, dissipationDensity f x ∂W.law) = -4 * ∫ v, entropySlope f v * Q W f f v := by
  let W := cutoff b γ ε
  obtain ⟨hi,hh⟩ := (slope_test hf).cut_weak hf he hγ
  have hi' : Integrable (entropyMove f) W.law := hi
  have hr := W.reverse_preserving.integrable_comp_of_integrable hi'
  have heq : dissipationDensity f = -(entropyMove f + entropyMove f ∘ reversal) :=
    funext (reversal_identity hf.density)
  refine ⟨heq.symm ▸ (hi'.add hr).neg,?_⟩
  change (∫ x, dissipationDensity f x ∂W.law) = _
  have hr' : (∫ x, entropyMove f (reversal x) ∂W.law) = ∫ x, entropyMove f x ∂W.law :=
    W.reverse_preserving.integral_comp' _
  change (∫ v, entropySlope f v * Q W f f v) = (1/2:ℝ) * ∫ x, entropyMove f x ∂W.law at hh
  change Integrable (fun x => entropyMove f (reversal x)) W.law at hr
  simp_rw [reversal_identity hf.density]
  rw [integral_neg,integral_add hi' hr,hr',hh]
  ring

theorem full_dissipation (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ) :
    Integrable (dissipationDensity f) (full b γ).law ∧
    (∫ v, entropySlope f v * softQ b γ f v) = -dissipationRate b γ f := by
  have ht := ((slope_test hf).cut_limit hf hb hγ).const_mul (-4)
  have he := cut_exhaustion hb γ (dissipation_positive hf.density)
    (fun _ he => (cut_dissipation hf he hγ).1)
    (ht.congr' ((eventually_good_cut hb).mono fun _ he => (cut_dissipation hf he hγ).2.symm))
  refine ⟨he.1,?_⟩
  rw [dissipationRate,he.2]
  ring

theorem rate_nonneg (hf : PositiveDensity f) (b : Angular) (γ : ℝ) :
    0 ≤ dissipationRate b γ f :=
  mul_nonneg (by norm_num) (integral_nonneg (dissipation_positive hf))

end LongTime

end FengWangKac.Boltzmann
