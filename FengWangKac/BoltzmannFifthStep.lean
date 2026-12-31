import FengWangKac.BoltzmannFifthTest

/-! # Angular integration of the masked fifth-moment inequality -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Late
open JointEntropyPair Sharp Sums InformationTheory LongTime Relaxation

variable {n k m : ℕ} {i j : Fin n} {W W' : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {p : Pair} {σ : Direction} {V : Configuration n} {F G : Configuration n → ℝ}
variable {x y z h X Y S I : ℝ} {Z : ∀ n, ℝ → State n}
variable {μ : Measure Velocity} {seq : ℕ → Velocity → ℝ} {φ : ℕ → ℕ}
variable {ξ η : Velocity} {ρ κ : ℝ} {ι : Type*}
open ParticleFI ParticleFI.Marginal
variable {P : Configuration n → Configuration n} {χ : Configuration n → ℝ}
variable {U H : Configuration n → Velocity}
variable {J : ℝ}

theorem step_bound5 (hb : First b) (hγ : VerySoft γ) (ht : Lip (probe5 (n := n) m) L)
    (hij : i ≠ j) (V : Configuration n) :
    Boltzmann.step (full b γ) i j (probe5 m) V ≤
      (b.betaTwo/2 * multiplier m V) * cost γ (extract i j V) := by
  let p := extract i j V
  let H (σ : Direction) := full b γ (p,σ) * jumpDiff i j (probe5 m) V σ
  let R := mirror (Boltzmann.incoming p)
  have hi : Integrable H surface := jump_integrable ht hij hb γ V
  have hp := mirror_preserving (Boltzmann.incoming p)
  have hi' : Integrable (fun σ => H (R σ)) surface := hp.integrable_comp_of_integrable hi
  have hR : (∫ σ,H (R σ) ∂surface) = ∫ σ,H σ ∂surface := hp.integral_comp' H
  have hu (σ : Direction) : H σ + H (R σ) ≤
      multiplier m V * cost γ p * secondWeight b (dot (Boltzmann.incoming p) σ) := by
    have hw := mul_le_mul_of_nonneg_left (full_pair hγ b p σ) (multiplier_nn m V)
    unfold H R
    rw [full_axial b γ p σ,probe_jump _ hij,probe_jump _ hij]
    unfold mirrorSum cosine at hw
    unfold dot
    dsimp only [p] at hw ⊢
    linarith only [hw]
  have hh := integral_mono (hi.add'' hi')
    ((b.second_integrable (Boltzmann.incoming p)).const_mul (multiplier m V * cost γ p)) hu
  rw [integral_add hi hi',hR,integral_const_mul,b.second_integral] at hh
  change (∫ σ, H σ ∂surface) ≤ _ * cost γ p
  linarith only [hh]

theorem generator5 (hn : 2 ≤ n) (hb : First b) (hγ : VerySoft γ)
    (m : ℕ) (V : Configuration n) :
    Boltzmann.master (full b γ) (probe5 m) V ≤ b.betaTwo/2 *
      (error V - mask m V * kept γ V/64) := by
  obtain ⟨L,ht⟩ := test (show 0 < n by omega) m
  have hh := pairs_mono (fun i j (hij : i < j) => step_bound5 hb hγ (lip_of_test ht) hij.ne V)
  rw [← pairs_mul] at hh
  have hp : 0 ≤ (n:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast (show 1 ≤ n by omega))
  refine (mul_le_mul_of_nonneg_left hh (inv_nonneg.mpr hp)).trans ?_
  have he := mul_le_mul_of_nonneg_left (normalized hn γ V) (mask_range m V).1
  have hx := mul_le_of_le_one_left (error_nonneg V) (mask_range m V).2
  change ((n:ℝ)-1)⁻¹ * (b.betaTwo/2 * multiplier m V * totalCost γ V) ≤ _
  rw [multiplier,show ((n:ℝ)-1)⁻¹ * (b.betaTwo/2 * (mask m V * portion V) * totalCost γ V) =
      b.betaTwo/2 * (mask m V * (((n:ℝ)-1)⁻¹ * (portion V * totalCost γ V))) by ring]
  exact mul_le_mul_of_nonneg_left (by linarith only [he,hx]) (div_nonneg b.second_pos.le zero_le_two)

end Late
end FengWangKac.Boltzmann
