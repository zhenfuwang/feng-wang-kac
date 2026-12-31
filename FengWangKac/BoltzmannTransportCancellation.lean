import FengWangKac.BoltzmannTransportQuadratic

/-! # Uniform cancellation for the sum of the two truncated energies -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}


open Continuation Continuation.Viscosity Continuation.Viscosity.Comparison
open Fisher KacFisherPropagation ParticleFI ParticleFI.Marginal Sums
open Appendix Appendix.ClassicalUpgrade

variable {k n : ℕ} {γ I J a c Λ l ν₀ : ℝ} {b : Angular} {β : ℝ → ℝ}
variable {f g h ψ : Velocity → ℝ} {p : Pair}
variable {U : ∀ k, ℝ → Configuration k → ℝ}
variable {Z : ∀ n, ℝ → State n} {φ : ℕ → ℕ} {u₀ : ℝ → Velocity → ℝ}
variable {S : Scheme b γ f} {B : Mixture b γ f I U}

variable {a₀ : Control} {p₀ : Observable}
variable {P : Fin k → Observable} {c₀ : Fin k → ℝ}

variable {A₁ : ∀ k, Configuration k → ℝ}
variable {μ₁ : DeFinetti A₁ I}

variable {a₁ : ℝ → Control} {P₁ : ℕ → Observable}
variable {a₂ : ℕ → ℝ → Control} {W₀ : Dynamics b γ}

variable {μ : Measure Ω} {A₂ : ℕ → Ω → ℝ}
open TopologicalSpace Metric

variable {A : ℕ → Control}
variable {a₃ : ℝ → Control}

variable {a₄ : ℝ → Velocity → ℝ} {J₀ : ℝ → ℝ}

variable {H₀ : Realization b γ f P₁ T u K L a₂ a₄ J₀} {W : Dynamics b γ}

variable {σ : ℕ → ℕ} {p₁ : Observable}
variable {g₁ g₂ : ℝ → Velocity → ℝ} {v₀ w₀ x₀ : Velocity}
variable {R₀ I₀ M₀ L₀ D₀ K₀ c₁ A₀ Q r₀ s₀ : ℝ}
open Fisher.Temporal JointEntropyPair Sharp LongTime
variable {H₁ F G A B₁ ρ d αθ ζ c₀ : ℝ} {e₀ : Event} {e : Direction}
variable {v₁ v₂ w₁ w₂ x₁ y₁ : Velocity}


theorem soften_pair (hd : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ B₁)
    (hc : 0 ≤ c) (hD : 0 ≤ d) (he : c+d = a+B₁) :
    soften δ c + soften δ d - (soften δ a + soften δ B₁) =
    δ*(2+δ*(a+B₁))*(c-a)*(B₁-c) / ((1+δ*a)*(1+δ*B₁)*((1+δ*c)*(1+δ*d))) := by
  rw [show soften δ c + soften δ d - (soften δ a + soften δ B₁) =
    (soften δ c-soften δ a) + (soften δ d-soften δ B₁) by ring,
    soften_sub hd hc ha,soften_sub hd hD hb]
  field_simp
  rw [show d = a+B₁-c by linarith]
  ring

theorem soften_pair_bound (hd : 0 < δ) (ha : 0 ≤ a) (hb : 0 ≤ B₁)
    (hc : 0 ≤ c) (hD : 0 ≤ d) (he : c+d = a+B₁)
    (hK : 0 ≤ K) (h : |c-a| * |B₁-c| ≤ 4*(a+B₁)*K) :
    |soften δ c + soften δ d - (soften δ a + soften δ B₁)| ≤ 8*K := by
  have hl : 1+δ*(a+B₁) ≤ (1+δ*a)*(1+δ*B₁) := by nlinarith [show 0 ≤ δ^2*a*B₁ by positivity]
  have hr : 1+δ*(a+B₁) ≤ (1+δ*c)*(1+δ*d) := by
    rw [← he]
    nlinarith [show 0 ≤ δ^2*c*d by positivity]
  have hq := mul_le_mul hl hr (by positivity) (by positivity)
  rw [soften_pair hd ha hb hc hD he,abs_div,abs_of_pos (by positivity :
    0 < (1+δ*a)*(1+δ*B₁)*((1+δ*c)*(1+δ*d))),div_le_iff₀ (by positivity),
    mul_assoc _ (c-a),abs_mul,abs_of_pos (by positivity : 0 < δ*(2+δ*(a+B₁))), abs_mul]
  refine (mul_le_mul_of_nonneg_left h (by positivity)).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hq (by positivity)))
  rw [← mul_assoc, mul_right_comm 8]
  exact mul_le_mul_of_nonneg_right (by
    nlinarith [sq_nonneg (δ*(a+B₁)),show 0 ≤ δ*(a+B₁) by positivity]) hK

theorem paired_distances (x v w y z : Velocity)
    (he : ‖y-x‖^2+‖z-x‖^2 = ‖v-x‖^2+‖w-x‖^2) :
    |‖y-x‖^2-‖v-x‖^2| * |‖w-x‖^2-‖y-x‖^2| ≤
      4*(‖v-x‖^2+‖w-x‖^2)*(‖w-y‖*‖v-y‖) := by
  have hm := mul_le_mul (square_distance y v x) (square_distance w y x)
    (abs_nonneg _) (by positivity)
  rw [norm_sub_rev y v, mul_mul_mul_comm, mul_comm ‖v-y‖] at hm
  refine hm.trans (mul_le_mul_of_nonneg_right ?_ (by positivity))
  nlinarith only [he,sq_nonneg ‖z-x‖,sq_nonneg (‖y-x‖-‖v-x‖),
    sq_nonneg (‖w-x‖-‖y-x‖),sq_nonneg (‖v-x‖-‖w-x‖),
    sq_nonneg ‖v-x‖,sq_nonneg ‖w-x‖]

theorem transverse_distance (p : Pair) (e : Direction) :
    ‖p.2 - (outgoing p e).1‖ ≤ 2 * speed p := by
  rw [outgoing_shift]
  dsimp
  rw [← sub_sub]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_sub_rev p.2 p.1]
  exact (add_le_add (le_refl (speed p)) (shift_le_speed _ _)).trans_eq (by ring)

def pairChange (ψ : Velocity → ℝ) (z : Event) :=
  ψ (after z).1 + ψ (after z).2 - (ψ (before z).1 + ψ (before z).2)

theorem energyTest_change (n : ℕ) (x : Velocity) (z : Event) :
    |pairChange (energyTest x n).ψ z| ≤
      16 * speed (before z) * ‖(before z).1 - (after z).1‖ := by
  have he := CapMass.centered_energy x z.1 z.2
  refine (soften_pair_bound (fraction_range n).1 (sq_nonneg _) (sq_nonneg _)
    (sq_nonneg _) (sq_nonneg _) he (by positivity : 0 ≤ ‖z.1.2-(after z).1‖ *
      ‖z.1.1-(after z).1‖) (paired_distances _ _ _ _ _ he)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right
    ((mul_le_mul_of_nonneg_left (transverse_distance z.1 z.2) (by norm_num : (0:ℝ) ≤ 8)).trans_eq
      (by unfold before; ring)) (norm_nonneg _)

end Transport
end FengWangKac.Boltzmann
