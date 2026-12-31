import FengWangKac.BoltzmannJumpGapSquare

/-! # Bounded continuous functional for the time-integrated collision discrepancy -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Late
open Continuation Continuation.PairLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

def penalty (W : Rate) (h : i ≠ j) (K : ℝ) (F : Configuration n → ℝ) :=
  swing W h F ^ 2 / (8*(1+K))

theorem penalty_nn (hw : W.pair.Bounded K) (h : i ≠ j) (F : Configuration n → ℝ) :
    0 ≤ penalty W h K F :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by norm_num) (add_nonneg zero_le_one hw.nonneg))

theorem penalty_bound (hw : W.pair.Bounded K) (h : i ≠ j) (hi : Integrable F)
    (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V,F V) ≤ 1) :
    ‖penalty W h K F‖ ≤ (2*K)^2 / (8*(1+K)) := by
  rw [Real.norm_of_nonneg (penalty_nn hw h F)]
  exact div_le_div_of_nonneg_right (pow_le_pow_left₀ (swing_nn W h F)
    (swing_mass hw h hi hp hm) _) (mul_nonneg (by norm_num) (add_nonneg zero_le_one hw.nonneg))

theorem penalty_limit {l : Filter ι} {V : ι → Configuration n → ℝ}
    (hw : W.pair.Bounded K) (h : i ≠ j) (hi : Integrable F)
    (hj : ∀ᶠ r in l, Integrable (V r)) (hl : Tendsto (fun r => ∫ x, |V r x - F x|) l (𝓝 0)) :
    Tendsto (fun r => penalty W h K (V r)) l (𝓝 (penalty W h K F)) :=
  ((swing_limit hw h hi hj hl).pow 2).div_const _

theorem penalty_cost {k : Fin n} (hw : W.pair.Bounded K) (hle : ∀ x, W x ≤ W' x) (h : i ≠ j)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V,F V) ≤ 1)
    (he : Equilibrium g) (hg : PositiveDensity g) (hn : 2 ≤ n) (hx : ExchangeableDensity F)
    (hf : FiniteProduction W' F g k) :
    penalty W h K F ≤ dissipation W' F g := by
  have hK := hw.nonneg
  refine (div_le_iff₀ (by positivity : (0:ℝ) < 8*(1+K))).mpr ?_
  linarith only [swing_square hw hle h hi hp hm he hg hn hx hf,dissipation_nonneg hf hg hp hn]

theorem sector_L1 {l : Filter ι} [l.IsCountablyGenerated] {Y : ι → State n}
    (hS : Sector S R) (hx : Band volume S d L x) (hl : Tendsto Y l (𝓝 x))
    (hy : ∀ᶠ r in l, Band volume S d L (Y r)) :
    Tendsto (fun r => ∫ V, |Y r V - x V|) l (𝓝 0) := by
  have hu {y : State n} (h : Band volume S d L y) :
      ∀ᵐ V ∂volume, ‖y V‖ ≤ S.indicator (fun _ => L) V := by
    filter_upwards [h.bounds,h.nonneg] with V hv hp
    rw [Real.norm_of_nonneg hp]
    by_cases hm : V ∈ S
    · rw [indicator_of_mem hm]
      exact (hv.1 hm).2
    rw [indicator_of_notMem hm]
    exact (hv.2 hm).le
  have hi := (integrableOn_const (C := L) hS.finite).integrable_indicator hS.measurable
  have hh := dominated_l2 hl (F := fun r V => |Y r V - x V|) (f := fun _ => (0:ℝ))
    (hi.add'' hi) (Eventually.of_forall fun r =>
      ((Lp.memLp (Y r)).1.sub (Lp.memLp x).1).norm) (by
        filter_upwards [hy] with r hr
        filter_upwards [hu hr,hu hx] with V h₁ h₂
        rw [Real.norm_of_nonneg (abs_nonneg _),← Real.norm_eq_abs]
        exact (norm_sub_le _ _).trans (add_le_add h₁ h₂))
    (fun _ _ => ae_of_all _ fun V h => by
      simpa only [sub_self,abs_zero] using (h.sub_const (x V)).abs)
  simpa only [integral_zero] using hh

end Late
end FengWangKac.Boltzmann
