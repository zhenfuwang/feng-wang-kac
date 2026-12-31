import FengWangKac.BoltzmannHSLuCenter

/-! # Uniform time modulus for empirical variances centered at viscosity limits -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Sharp.Sobolev

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {G J H : Velocity → Velocity} {Gs : ℕ → Velocity → Velocity}
variable {Ω Ω' : Type} [MeasurableSpace Ω] [MeasurableSpace Ω']
variable {μ : Measure Ω} {μ' : Measure Ω'}
variable {V W : Ω → Velocity} {Vs Ws : ℕ → Ω → Velocity}
variable {𝒰 : Ultrafilter ℕ}

variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}


open Appendix.Regularized Viscosity
open Partial.Smoothing
variable {P : Scheme b γ f} {Z : ∀ n, ℝ → State n}
variable {J₁ J₂ : Pair → ℝ} {X₁ X₂ : Configuration n → ℝ} {i₁ i₂ : Fin n}

variable {W₀ W' : Rate} {F F' : Event → ℝ} {X₀ : Spin}
variable {V₀ : Event} {M₀ : ℝ≥0∞}


def variance (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ)
    (ψ : Velocity → ℝ) (n : ℕ) (t : ℝ) :=
  ∫ V, (empiricalAverage ψ V - ∫ v, ψ v * u t v)^2 * family Z t n V

namespace Action

theorem target (hf : Density f) (hu : ∀ v, |ψ v| ≤ 1) :
    |∫ v, ψ v * f v| ≤ 1 := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le hf.integrable ?_).trans_eq hf.mass
  filter_upwards with v
  rw [norm_mul,Real.norm_of_nonneg (hf.nonneg _)]
  exact mul_le_of_le_one_left (hf.nonneg _) (hu v)

theorem target_gap (hf : Density f) (hg : Density g) (hp : Continuous ψ) (hu : ∀ v, |ψ v| ≤ 1) :
    |(∫ v, ψ v * f v) - ∫ v, ψ v * g v| ≤ velocityL1 f g := by
  have hh (v) : ‖ψ v‖ ≤ 1 := hu v
  rw [← integral_sub (hf.integrable.bdd_mul hp.aestronglyMeasurable ⟨1,hh⟩)
    (hg.integrable.bdd_mul hp.aestronglyMeasurable ⟨1,hh⟩)]
  rw [← Real.norm_eq_abs]
  refine norm_integral_le_of_norm_le (hf.integrable.sub' hg.integrable).abs ?_
  filter_upwards with v
  rw [← mul_sub,norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (hh v)

theorem variance_eq (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ)
    (ψ : Velocity → ℝ) (n : ℕ) (s : ℝ) :
    variance Z u ψ n s = expectation (Z n s) (square ψ (∫ v, ψ v * u s v)) := by
  unfold variance family expectation square
  simp_rw [mul_comm (_^2)]

theorem increment (hP : P.Limit φ u) (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hp : Continuous ψ) (hu : ∀ v, |ψ v| ≤ 1)
    (hψ : Small ψ B) (hn : 2 ≤ n) (hs : 0 ≤ s) (ht : s ≤ t) :
    let Z := particles hf hb hγ
    |variance Z u ψ n t - variance Z u ψ n s| ≤
      2 * √(cost f * ((t-s)*(((4*B)^2/2*b.betaTwo)/2))) + 4 * (P.modulus*(t-s)) := by
  intro Z
  have ht' := hs.trans ht
  have h₁ := target (hP.density _ hs) hu
  have h₂ := target (hP.density _ ht') hu
  have hc := centering hp hu h₂ h₁ (LongTime.law hf hb hγ hn ht')
  have hd := (target_gap (hP.density _ ht') (hP.density _ hs) hp hu).trans
    (hP.lipschitz ht' hs)
  rw [abs_of_nonneg (sub_nonneg.mpr ht)] at hd
  have hh := fixed_center hf hn hb hγ hp hu hψ h₁ hs ht
  rw [variance_eq,variance_eq]
  exact (abs_sub_le _ _ _).trans ((add_le_add hc hh).trans
    ((add_le_add (mul_le_mul_of_nonneg_left hd (by norm_num : (0:ℝ) ≤ 4))
      le_rfl).trans_eq (add_comm _ _)))

theorem uniform_modulus (hP : P.Limit φ u) (hf : LogSlice f c C a A L) (hb : b.Folded)
    (hγ : VerySoft γ) (hd : ContDiff ℝ 2 ψ) (hc : HasCompactSupport ψ)
    (hu : ∀ v, |ψ v| ≤ 1) :
    let Z := particles hf hb hγ
    ∃ ρ : ℝ → ℝ, Continuous ρ ∧ ρ 0 = 0 ∧ ∀ n, 2 ≤ n → ∀ s ≥ 0, ∀ t ≥ 0,
      |variance Z u ψ n t - variance Z u ψ n s| ≤ ρ |t-s| := by
  intro Z
  obtain ⟨B,_,hB⟩ := smooth_small hd hc
  let ρ := fun r => 2 * √(cost f * (r*(((4*B)^2/2*b.betaTwo)/2))) + 4 * (P.modulus*r)
  refine ⟨ρ,by unfold ρ; fun_prop,by simp [ρ],fun n hn s hs t ht => ?_⟩
  rcases le_total s t with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact increment hP hf hb hγ hd.continuous hu hB hn hs h
  rw [abs_sub_comm,abs_sub_comm t s,abs_of_nonneg (sub_nonneg.mpr h)]
  exact increment hP hf hb hγ hd.continuous hu hB hn ht h

end Action

end Continuation.PairLimit
end FengWangKac.Boltzmann
