import FengWangKac.BoltzmannHSUoSlice
import FengWangKac.BoltzmannHSLkUniform

/-! # A bounded slice uniform over a class of initial laws -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Partial
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P Q N G Z V σ d₀ p q τ₀ η₀ : ℝ}
namespace UniformCrossing
open Fisher.LocalCap
open Viscosity
variable {I J W E U₀ H₀ D₀ R₀ t t₀ t₁ α₀ p₀ q₀ γ₃ Λ : ℝ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f} {i m₀ : ℕ}
variable {χ₀ s₀ C₀ A₀ γ₄ γ₅ d₁ e₁ N₀ N₁ V₀ L₀ M₀ I₀ G₀ J₀ : ℝ}
variable {m₁ m₂ m₃ j₀ j₁ : ℕ}

def cube (I : ℝ) := sobolevFactor ^ 6 * (I / 4) ^ 3

theorem reduce (hf : LogSlice f c C a A L) (h : n ≤ j) (hm : moment (2*(j+6)) f ≤ N) :
    moment (2*(n+6)) f ≤ N :=
  (Uniform.moment_le hf (show 0 < 2*(j+6) by omega) (by omega)).trans hm

theorem common_slice (H : Balance γ₀ ν₀ σ k) (hb : PowerAngles b β ν₀ (π/2) l D) (I : ℝ) :
    ∃ n : ℕ, ∀ N : ℝ, ∃ X > (0:ℝ), ∀ ⦃γ Λ T c C a A L : ℝ⦄ ⦃u : ℝ → Velocity → ℝ⦄,
      γ ∈ Icc γ₀ (-2) → Fisher.SphereGap (unfolded b) Λ → γ^2 ≤ 4*Λ →
      LogSolution b γ u T c C a A L → Fisher.information (u 0) ≤ I →
      moment 2 (u 0) ≤ I → moment (2*(n+6)) (u 0) ≤ N →
      ∀ s ≥ 0, s+1 ≤ T → ∃ t ∈ Ioc s T, ∀ v, u t v ≤ X := by
  obtain ⟨p,hp,hu⟩ := exists_between H.ratio
  obtain ⟨q,hq,hq'⟩ := exists_between hu
  have hp' := (mul_pos H.positive H.exponent).trans hp
  obtain ⟨G,hG,n,hn,ha⟩ := peak H hp hq hq' hb b.second_pos I (cube I)
  refine ⟨n,fun N => ?_⟩
  obtain ⟨K,_,hk⟩ := Uniform.moments hb H.soft n I N
  obtain ⟨M,hM,hd⟩ := ha K
  obtain ⟨Z,hZ,hz⟩ := ((eventually_gt_atTop (0:ℝ)).and
    (eventually_gt_atTop ((1+2*p*G*I)/p))).exists
  obtain ⟨X,hX,hX'⟩ := ((eventually_ge_atTop M).and
    ((tendsto_rpow_atTop (sub_pos.mpr hq)).eventually (eventually_ge_atTop (G+Z+1/2)))).exists
  refine ⟨X,one_pos.trans_le (hM.trans hX),?_⟩
  intro γ Λ T c C a A L u hγ hg hs hu hi he hm s h₀ hT
  have hsoft : VerySoft γ := ⟨H.soft.1.trans_le hγ.1,hγ.2⟩
  refine short_slice hu hb hsoft hg hs hp' hq hG hZ ?_
    (hM.trans hX) hX hX' h₀ (by linarith) ?_
  · intro t ht
    have hf := hu.slice _ ht
    have h₂ : Expected volume (Relaxation.weight 2 (u t)) I :=
      ⟨weight_int hf (by decide),(energy_conserved hf hu.initial
        (LongTime.moments hu hb.folded hsoft ht)).le.trans he⟩
    exact hd (Dominates.refl hb) hsoft hγ.1 hf h₂
      ((Fisher.regular_cubic hu hb hsoft hg hs ht).trans (Uniform.cubic_cap hi))
      ((Fisher.regular_antitone hu hb hsoft hg hs (left_mem_Icc.mpr hu.time) ht ht.1).trans hi)
      ⟨weight_int hf hn,hk hγ hg hs hu hi hm t ht⟩
  · linarith only [mul_le_mul_of_nonneg_left hi (by positivity : 0 ≤ 2*p*G),
      (div_lt_iff₀ hp').mp hz,mul_le_mul_of_nonneg_left (by linarith only [hT] : 1 ≤ T-s)
        (mul_pos hp' hZ).le]

end UniformCrossing
end FengWangKac.Boltzmann.Continuation.Partial
