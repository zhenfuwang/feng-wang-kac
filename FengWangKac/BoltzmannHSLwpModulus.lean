import FengWangKac.BoltzmannHSLwoFinite

/-! # Global time and space moduli for the smoothed hierarchy -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace ParticleFI

open MeasureTheory
open scoped ContDiff ENNReal

variable {n : ℕ} {i j : Fin n} {V W : Configuration n} {p : Pair} {σ e d : Direction}
variable {F G H : Configuration n → ℝ} {x y z : State n} {C : Set (State n)}
variable {b : Angular} {γ ε δ Λ c h s t a r M K L : ℝ}

variable {τ u ν₀ l D : ℝ} {β : ℝ → ℝ}
variable {f g q : C(Direction, ℝ)} {R : Orthogonal}

variable {P : ℝ → SphereOperator} {ξ η v w u₀ : Velocity}
variable {A : Velocity →L[ℝ] Velocity} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]

variable {α β₀ : ℝ} {π₀ : Equiv.Perm (Fin n)}

namespace Marginal
open LongTime KacFisherPropagation

variable {k : ℕ} {ι : Fin k ↪ Fin n} {i₀ j₀ : Fin k} {X₀ Y₀ : Configuration k}
variable {P₀ Q₀ : Configuration k → ℝ} {Y : Configuration n → Velocity}
variable {C₀ A₀ I : ℝ} {f₀ : Velocity → ℝ}

variable {Z : ∀ n, ℝ → State n}

theorem Chain.time (hz : Chain b γ f₀ I Z) (hn : 2 ≤ n) (hk : k+1 ≤ n)
    (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : ContDiff ℝ 2 P₀) (hl : Lip P₀ L) (hM : ∀ V, ‖P₀ V‖ ≤ M) :
    ‖expect (block Z k n t) P₀ - expect (block Z k n s) P₀‖ ≤
      k * price b L I * |t-s| := by
  have hu {s t : ℝ} (hs : 0 ≤ s) (ht : s ≤ t) :
      ‖expect (block Z k n t) P₀ - expect (block Z k n s) P₀‖ ≤
        k * price b L I * |t-s| := by
    rw [(hz.bbgky hn hk hs ht hr hl hM).2]
    refine intervalIntegral.norm_integral_le_of_norm_le_const fun r hr' => ?_
    have h₀ : 0 ≤ r := hs.trans ((uIoc_of_le ht ▸ hr' : r ∈ Ioc s t).1.le)
    exact drift_bound (hz.member hn (Nat.le_of_succ_le hk) h₀)
      (hz.member hn hk h₀) hz.first hz.soft hl hn hk
  rcases le_total s t with h|h
  · exact hu hs h
  rw [norm_sub_rev,abs_sub_comm]
  exact hu ht h

theorem kernel_lip (h : Lip F L) (V : Configuration n) : Lip (fun W => F (V-W)) L := by
  refine ⟨h.nonneg,h.cont.comp (continuous_const.sub continuous_id),fun X Y =>
    (h.modulus _ _).trans_eq ?_⟩
  rw [sub_sub_sub_cancel_left,norm_sub_rev]

theorem Chain.time_smoothed (hz : Chain b γ f₀ I Z) (hn : 2 ≤ n) (hk : k+1 ≤ n)
    (hs : 0 ≤ s) (ht : 0 ≤ t) {m : ℕ} (h : TestBound (particleBump (N := k) m) L)
    (W : Configuration k) :
    ‖particleMollify m (block Z k n t) W - particleMollify m (block Z k n s) W‖ ≤
      k * price b L I * |t-s| :=
  hz.time hn hk hs ht (h.smooth.comp (contDiff_const.sub contDiff_id))
    (kernel_lip (lip_of_test h) W) (fun _ => h.value _)

theorem FisherLaw.smoothed_le (hf : FisherLaw F I) {m : ℕ}
    (h : TestBound (particleBump (N := n) m) L) (V : Configuration n) :
    |particleMollify m F V| ≤ L := by
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hf.integrable.const_mul L) ?_).trans_eq ?_
  · filter_upwards [hf.nonneg] with W hW
    rw [norm_smul,Real.norm_of_nonneg hW]
    exact mul_le_mul_of_nonneg_right (h.value _) hW
  rw [integral_const_mul,hf.mass,mul_one]

theorem FisherLaw.space_smoothed (hf : FisherLaw F I) {m : ℕ}
    (h : TestBound (particleBump (N := n) m) L) (V W : Configuration n) :
    ‖particleMollify m F V - particleMollify m F W‖ ≤ L * ‖V-W‖ := by
  have hi := particleMollify_integrand hf.integrable.locallyIntegrable m
  rw [particleMollify,particleMollify,← integral_sub (hi V) (hi W)]
  refine (norm_integral_le_of_norm_le (hf.integrable.const_mul (L * ‖V-W‖)) ?_).trans_eq ?_
  · filter_upwards [hf.nonneg] with U hU
    rw [← sub_smul,norm_smul,Real.norm_of_nonneg hU]
    refine mul_le_mul_of_nonneg_right ((lip_of_test h).modulus _ _ |>.trans_eq ?_) hU
    rw [sub_sub_sub_cancel_right]
  rw [integral_const_mul,hf.mass,mul_one]

end Marginal
end ParticleFI
end FengWangKac.Boltzmann
