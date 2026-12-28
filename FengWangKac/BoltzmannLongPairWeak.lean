import FengWangKac.BoltzmannLongPairIntegral

/-! # The signed collision form for very soft potentials, including the endpoint -/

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

def signedRate (b : Angular) (γ : ℝ) (f ψ : Velocity → ℝ) :=
  (-1/4:ℝ) * ∫ x, signedChange f ψ x ∂(full b γ).law

theorem pre_post (f ψ : Velocity → ℝ) (x : Event) :
    signedChange f ψ x = -(product f f (before x) * collisionChange ψ x +
      product f f (before (reversal x)) * collisionChange ψ (reversal x)) := by
  simp only [signedChange,collisionChange,before_reverse,after_reverse]
  ring

theorem signed_reverse (W : Rate)
    (hi : Integrable (fun x => product f f (before x) * collisionChange ψ x) W.law) :
    (∫ x, signedChange f ψ x ∂W.law) =
      -4 * ((1/2:ℝ)*∫ x, product f f (before x) * collisionChange ψ x ∂W.law) := by
  let H := fun x => product f f (before x) * collisionChange ψ x
  change Integrable H W.law at hi
  have hj := W.reverse_preserving.integrable_comp_of_integrable hi
  change Integrable (fun x => H (reversal x)) W.law at hj
  have hr : (∫ x, H (reversal x) ∂W.law) = ∫ x, H x ∂W.law :=
    W.reverse_preserving.integral_comp' H
  change (∫ x, signedChange f ψ x ∂W.law) = -4 * (1/2 * ∫ x, H x ∂W.law)
  have hd : signedChange f ψ = fun x => -(H x + H (reversal x)) := funext (pre_post f ψ)
  rw [hd,integral_neg,integral_add hi hj,hr]
  ring

theorem cut_signed (hf : LogSlice f c C a A L) (he : GoodCut b ε) (hγ : VerySoft γ)
    (hk : QuadraticTest ψ K) :
    (∫ x, signedChange f ψ x ∂(cutoff b γ ε).law) =
      -4 * ∫ v, ψ v * Q (cutoff b γ ε) f f v := by
  obtain ⟨hi,hh⟩ := hk.cut_weak hf he hγ
  rw [hh]
  exact signed_reverse _ hi

theorem signed_formula (hf : LogSlice f c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hd : ContDiff ℝ 2 ψ) (hB : Curvature ψ B) :
    Integrable (signedChange f ψ) (full (unfolded b) γ).law ∧
    signedRate (unfolded b) γ f ψ = ∫ v, ψ v * softQ b γ f v := by
  have hi := signed_integrable hf hb hγ hd hB
  obtain ⟨hi',he⟩ := flip_law b γ hi (flip_signed f ψ)
  have hk := curvature_growth hd hB
  have ht := (hk.cut_limit hf hb hγ).const_mul (-4)
  have hh := (portion_cover hb γ).integral_tendsto_of_countably_generated hi
  have hx : (∫ x, signedChange f ψ x ∂(full b γ).law) = -4 * ∫ v, ψ v * softQ b γ f v := by
    refine tendsto_nhds_unique hh (ht.congr' ?_)
    filter_upwards [eventually_good_cut hb] with ε h
    rw [portion_integral h,cut_signed hf h hγ hk]
  exact ⟨hi',by rw [signedRate,he,hx]; ring⟩

end LongTime

end FengWangKac.Boltzmann
