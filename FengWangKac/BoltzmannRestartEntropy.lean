import FengWangKac.BoltzmannRestartIteration
import FengWangKac.BoltzmannHSLtDual

/-! # Transferring a fast product estimate through a sublinear entropy cost -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Fluctuation.Restart
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix
open Sharp.Rosenthal
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {Z₀ : ℝ → ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}
variable {size : ℕ → ℕ} {m₀ j₁ k₁ : ℕ} {J : ℝ → ℝ} {probeSeq : ℕ → ℝ → ℝ}
variable {defect : ℕ → ℕ → ℝ}

theorem unit_entropy (h : EntropyPair F G) (hx : Subunit x) (hs : 0 < s) :
    s * (∫ V, F V * x V) ≤ totalEntropy F G +
      s * exp s * ∫ V, G V * x V := by
  let y : Configuration n → ℝ := fun V => min 1 (max 0 (x V))
  have ht : PairLimit.Test y 1 := by
    refine ⟨measurable_const.inf (measurable_const.sup (Lp.stronglyMeasurable x).measurable),
      zero_le_one,fun V => ?_⟩
    have h₀ : 0 ≤ y V := le_min zero_le_one (le_max_left _ _)
    rw [abs_of_nonneg h₀]
    exact min_le_left _ _
  have he (H : Configuration n → ℝ) : (∫ V, H V * x V) = ∫ V, H V * y V := by
    refine integral_congr_ae ?_
    filter_upwards [hx] with V hV
    rw [show y V = x V by unfold y; rw [max_eq_right hV.1,min_eq_right hV.2]]
  rw [he F,he G]
  simpa only [mul_one] using PairLimit.Comparison.entropy_test h ht
    (fun V => le_min zero_le_one (le_max_left _ _)) hs

theorem change_law {U Y : ∀ n, State n} {G : ∀ n, Configuration n → ℝ}
    (hsz : Tendsto size atTop atTop) (K : ℝ)
    (hc : ∀ᶠ n in atTop, EntropyPair (U n) (G n) ∧ Subunit (Y n) ∧
      totalEntropy (U n) (G n) ≤ K * size n)
    (hp : Fast size (fun n => ∫ V, G n V * Y n V)) :
    Tendsto (fun n => ⟪U n,Y n⟫_ℝ) atTop (𝓝 0) := by
  simp only [pairing]
  rw [tendsto_order]
  constructor
  · intro ε hε
    filter_upwards [hc] with n hn
    exact hε.trans_le (integral_nonneg_of_ae (hn.1.nonneg.and hn.2.1 |>.mono
      fun _ hx => mul_nonneg hx.1 hx.2.1))
  intro ε hε
  have hl : 0 < log 2 := log_pos (by norm_num)
  obtain ⟨k,hk⟩ := exists_nat_gt (max 0 (K / (ε/2 * log 2)))
  have hk' : 0 < k := by exact_mod_cast (lt_of_le_of_lt (le_max_left _ _) hk)
  have ha := (div_lt_iff₀ (by positivity : 0 < ε/2 * log 2)).mp
    (lt_of_le_of_lt (le_max_right _ _) hk)
  filter_upwards [hc, hsz.eventually (eventually_gt_atTop 0),
    (hp k hk').eventually (gt_mem_nhds (half_pos hε))] with n hn hs hv
  let d := (k * size n : ℕ) * log 2
  have hd : 0 < d := by unfold d; positivity
  have he : exp d = 2^(k*size n) := by
    unfold d
    rw [exp_nat_mul,exp_log (by norm_num : (0:ℝ) < 2)]
  have hu := unit_entropy hn.1 hn.2.1 hd
  rw [he,mul_assoc d] at hu
  have hK : K * size n < d * (ε/2) := by
    unfold d
    push_cast
    linarith only [mul_lt_mul_of_pos_right ha (Nat.cast_pos.mpr hs : (0:ℝ) < size n)]
  refine (mul_lt_mul_iff_right₀ hd).mp ?_
  exact hu.trans_lt ((add_lt_add (hn.2.2.trans_lt hK) (mul_lt_mul_of_pos_left hv hd)).trans_eq
    (by ring))

end Continuation.Fluctuation.Restart
end FengWangKac.Boltzmann
