import FengWangKac.BoltzmannAngularLimit
import FengWangKac.BoltzmannPairMajorant

/-! # A time- and cutoff-independent integrable bound for generator tests -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann

variable {n : ℕ} {i j : Fin n} {W W' : Rate} {L M : ℝ}
variable {F G : Configuration n → ℝ} {x y : State n} {t : ℝ}
variable {b : Angular} {γ ε δ : ℝ}
variable {f : Velocity → ℝ} {a C : ℝ}

variable {D : ℝ}

theorem pairs_norm {P Q : Fin n → Fin n → ℝ} (h : ∀ i j, i < j → ‖P i j‖ ≤ Q i j) :
    ‖pairs P‖ ≤ pairs Q := by
  unfold pairs
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ =>
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  split
  · next he => exact h i j he
  exact norm_zero.le

theorem pairs_mul (P : Fin n → Fin n → ℝ) (a : ℝ) :
    a * pairs P = pairs (fun i j => a * P i j) := by
  simp only [pairs,Finset.mul_sum,mul_ite,mul_zero]

def generatorBound (b : Angular) (γ D : ℝ) (V : Configuration n) :=
  ((n:ℝ)-1)⁻¹ * pairs (fun i j => 1/2 *
    (D * kinetic γ (speed (extract i j V)) * b.betaTwo))

theorem generatorBound_integrable (hl : -3 ≤ γ) (hγ : γ ≤ 0) (ha : 0 < a) (C D : ℝ)
    (b : Angular) : Integrable (fun V : Configuration n =>
      profile C a V * generatorBound b γ D V) := by
  unfold generatorBound
  simp_rw [mul_left_comm (profile C a _) ((n:ℝ)-1)⁻¹,pairs_mul _ (profile C a _)]
  apply Integrable.const_mul
  refine integrable_pairs (H := fun i j V => profile C a V *
    (1/2 * (D * kinetic γ (speed (extract i j V)) * b.betaTwo))) (fun i j h => ?_)
  apply ((kinetic_profile hl hγ ha C h.ne).const_mul (D * b.betaTwo / 2)).congr
  filter_upwards with V
  ring

theorem master_bound (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (hg : TestBound G D)
    (hε : 0 < ε) (he : ε ≤ π/2) (V : Configuration n) :
    ‖master (cutoff b γ ε) G V‖ ≤ generatorBound b γ D V := by
  rw [master,norm_mul,Real.norm_of_nonneg (partner_nonneg hn)]
  exact mul_le_mul_of_nonneg_left (pairs_norm fun _ _ h =>
    cutoff_step_bound hb hγ hg h.ne hε he V) (partner_nonneg hn)

theorem generator_bound (hn : 2 ≤ n) (hb : b.Folded) (hγ : γ ≤ 0) (hg : TestBound G D)
    (V : Configuration n) : ‖generator b γ G V‖ ≤ generatorBound b γ D V := by
  refine le_of_tendsto (generator_limit hb hγ hg V).norm ?_
  filter_upwards [Ioc_mem_nhdsGT (half_pos pi_pos)] with ε he
  exact master_bound hn hb hγ hg he.1 he.2 V

theorem test_bound_of_profile {B : Configuration n → ℝ} (hf : ∀ᵐ V ∂volume,
    F V ∈ Icc 0 (profile C a V)) (hg : ∀ V, ‖G V‖ ≤ B V) :
    ∀ᵐ V ∂volume, ‖F V * G V‖ ≤ profile C a V * B V := by
  filter_upwards [hf] with V hv
  rw [norm_mul,Real.norm_of_nonneg hv.1]
  exact mul_le_mul hv.2 (hg V) (norm_nonneg _) (hv.1.trans hv.2)

end FengWangKac.Boltzmann
