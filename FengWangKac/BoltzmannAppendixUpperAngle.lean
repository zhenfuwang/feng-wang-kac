import FengWangKac.BoltzmannAppendixUpperShift

/-! # The Jacobian and the second difference in the angular drift at an upper contact -/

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

theorem drift_split (hf : Background f B) (hγ : VerySoft γ) (ht : FoldAngle θ)
    (v : Velocity) :
    Decay.angularDrift γ f v θ =
      gainFactor γ θ * (∫ x, Decay.reflected f v θ x ∂spinLaw γ) +
      2 * (gainFactor γ θ - 1) * (∫ x, Decay.incomingMass f v x ∂spinLaw γ) := by
  have hn : 0 < cos (-θ/2) := by rw [neg_div,Real.cos_neg]; exact ht.half_pos
  have he : gainFactor γ (-θ) = gainFactor γ θ := by
    rw [gainFactor,neg_div,Real.cos_neg,gainFactor]
  unfold Decay.reflected Decay.angularDrift
  rw [integral_sub ((hf.moved_int hγ v θ).add'' (hf.moved_int hγ v (-θ)))
      ((hf.incoming_int hγ v).const_mul 2),integral_const_mul,
    integral_add (hf.moved_int hγ v θ) (hf.moved_int hγ v (-θ)),
    integral_add (hf.change_int hγ ht.half_pos v) (hf.change_int hγ hn v),
    hf.integral_change hγ ht.half_pos v,hf.integral_change hγ hn v,he]
  ring

theorem incoming_bound (hf : Background f B) (hγ : VerySoft γ) (v : Velocity) :
    (∫ x, Decay.incomingMass f v x ∂spinLaw γ) ≤ f v * momentCost γ B 1 := by
  have hm := hf.moment hγ v
  unfold Decay.incomingMass
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((integral_mono (hf.partner_int hγ v) hm.integrable
    (fun x => le_mul_of_one_le_left (hf.nonneg _) (spinWeight_one x))).trans hm.le)
    (hf.nonneg v)

def upperPrice (γ B s K M : ℝ) := 48*s*momentCost γ K M + 2*momentCost γ B 1

theorem upperPrice_nonneg (γ : ℝ) (hb : 0 ≤ B) (hs : 0 ≤ s) (hk : 0 ≤ K) (hm : 0 ≤ M) :
    0 ≤ upperPrice γ B s K M :=
  add_nonneg (mul_nonneg (by positivity) (momentCost_nonneg γ hk hm))
    (mul_nonneg two_pos.le (momentCost_nonneg γ hb zero_le_one))

theorem Highest.angle (hh : Highest s f v) (hs : 0 ≤ s) (hf : Background f B)
    (hg : Input (profile s f) K) (hγ : VerySoft γ) (ht : FoldAngle θ) :
    Decay.angularDrift γ f v θ ≤ 2*f v*upperPrice γ B s K (∫ y, profile s f y) * sin θ^2 := by
  have h₀ := hf.nonneg v
  have h₁ := (hf.nonneg 0).trans (hf.bound 0)
  have h₂ := momentCost_nonneg γ hg.cap (integral_nonneg (μ := volume) hg.nonneg)
  have h₃ := momentCost_nonneg γ h₁ zero_le_one
  have he := (hg.moment hγ v).scale (show 0 ≤ 48*s*f v*sin θ^2 by positivity)
  have hr := (integral_mono (hf.reflected_int hγ v θ) he.integrable
    (hh.reflected hs hf.nonneg ht)).trans he.le
  have hg₁ := ht.gain_ge hγ
  have hg₂ := (le_abs_self _).trans (ht.gain_defect hγ)
  rw [drift_split hf hγ ht,upperPrice]
  have hx := mul_le_mul_of_nonneg_left hr (zero_le_one.trans hg₁)
  have hy := mul_le_mul_of_nonneg_right (ht.gain_le hγ)
    (show 0 ≤ 48*s*f v*sin θ^2 * momentCost γ K (∫ y, profile s f y) by positivity)
  have hz := mul_le_mul_of_nonneg_left (incoming_bound hf hγ v)
    (show 0 ≤ 2*(gainFactor γ θ - 1) by linarith only [hg₁])
  have hw := mul_le_mul_of_nonneg_right hg₂ (show 0 ≤ f v * momentCost γ B 1 by positivity)
  linarith only [hx,hy,hz,hw]

end Regularized
end Appendix

end FengWangKac.Boltzmann
