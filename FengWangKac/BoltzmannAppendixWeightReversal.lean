import FengWangKac.BoltzmannAppendixFiniteProduct

/-! # Reversing the unbounded exponential test by transferring its weight to the partner -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Appendix
namespace Regularized
open Higher HigherBernstein Bernstein Decay
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory
open scoped ContDiff

variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l c C a A L B K M R T α r s t d δ ε τ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {H J : ℝ → ℝ} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n}
variable {Z : ∀ n, ℝ → State n}
variable {x₀ y₀ z ξ η : Velocity} {h h₀ g₀ f₀ : Velocity → ℝ}
variable {D' U U' V₀ B' σ₀ σ₁ α₀ L₀ L₁ L₂ R₀ t₀ T₀ : ℝ}
variable {k₀ m₀ j₀ : ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ} {rates : ℕ → Rate}
variable {stops : ℕ → ℝ} {φ : ℕ → ℕ}
variable {ρ : Measure ℝ} {Λ Λ₀ P₀ : ℝ} {P : Velocity → ℝ} {I : Word} {j₁ j₂ : Fin 3}

def tested (s : ℝ) (h : Velocity → ℝ) (z : Event) :=
  gauss s (before z).2 * (product h h (after z) - incomingProduct h z)

def dual (s : ℝ) (h : Velocity → ℝ) (z : Event) :=
  (gauss s (after z).2 - gauss s (before z).2) * incomingProduct h z

theorem dual_meas (s : ℝ) (hh : Continuous h) : Measurable (dual s h) :=
  (((gauss_smooth s).continuous.measurable.comp continuous_outgoing.measurable.snd).sub
    ((gauss_smooth s).continuous.measurable.comp (measurable_snd.comp measurable_fst))).mul
      (incoming_meas hh)

theorem weighted_pair (s : ℝ) (f : Velocity → ℝ) (p : Pair) :
    product (profile s f) (profile s f) p = exp (s*energy p) * product f f p := by
  unfold product profile energy
  rw [mul_add,Real.exp_add]
  ring

theorem tested_identity (s : ℝ) (f : Velocity → ℝ) (z : Event) :
    tested s (profile s f) z = exp (s*‖(before z).1‖^2) *
      (product f f (after z) - product f f (before z)) := by
  have he : energy (after z) = energy (before z) := energy_outgoing _ _
  rw [tested,incomingProduct,weighted_pair,weighted_pair,he,← mul_sub,
    gauss,← mul_assoc,← exp_add,energy]
  congr 2
  ring

theorem nested_tested (s : ℝ) (f : Velocity → ℝ) (W : Rate) :
    nested W (tested s (profile s f)) = profile s (Q W f f) := by
  funext v
  rw [nested,profile,Q_eq]
  simp only [tested_identity,product,after,before]
  simp_rw [mul_left_comm (W _) (exp _),integral_const_mul]

theorem weighted_reversal (hi : Integrable (incomingProduct h) W.law) (hs : 0 ≤ s) :
    Integrable (tested s h) W.law ∧ Integrable (dual s h) W.law ∧
    (∫ z, tested s h z ∂W.law) = ∫ z, dual s h z ∂W.law := by
  let P := fun z : Event => gauss s (after z).2 * incomingProduct h z
  let Q := fun z : Event => gauss s (before z).2 * incomingProduct h z
  have hg := (gauss_smooth s).continuous.measurable
  have hb (v) : ‖gauss s v‖ ≤ 1 :=
    (Real.norm_of_nonneg (gauss_pos _ _).le).trans_le (gauss_one hs v)
  have hp : Integrable P W.law :=
    hi.bdd_mul (hg.comp continuous_outgoing.measurable.snd).aestronglyMeasurable ⟨1,fun _ => hb _⟩
  have hq : Integrable Q W.law :=
    hi.bdd_mul (hg.comp (measurable_snd.comp measurable_fst)).aestronglyMeasurable
      ⟨1,fun _ => hb _⟩
  have hr := W.reverse_preserving.integrable_comp_of_integrable hp
  have h₁ : tested s h = fun z => P (reversal z) - Q z := by
    funext z
    simp only [tested,P,Q,incomingProduct,after_reverse,before_reverse,mul_sub]
  have h₂ : dual s h = fun z => P z - Q z := by
    funext z
    rw [dual,sub_mul]
  rw [h₁,h₂]
  refine ⟨hr.sub' hq,hp.sub' hq,?_⟩
  rw [integral_sub (show Integrable (fun z => P (reversal z)) W.law from hr) hq,
    integral_sub hp hq,W.reverse_preserving.integral_comp' P]

theorem profile_integral (hf : Input (profile s f) K) (hs : 0 ≤ s)
    (hγ : VerySoft γ) (hb : b.Cutoff) :
    (∫ v, profile s (Q (full b γ) f f) v) = ∫ z, dual s (profile s f) z ∂(full b γ).law := by
  obtain ⟨hi,_,he⟩ := weighted_reversal (incoming_product_int hf hγ hb) hs
  rw [← he,← integral_nested hi,nested_tested]

end Regularized
end Appendix

end FengWangKac.Boltzmann
