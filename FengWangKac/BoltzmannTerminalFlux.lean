import FengWangKac.BoltzmannTerminalSquare
import FengWangKac.BoltzmannLongCutoff
import FengWangKac.BoltzmannSingleCollision

/-! # Entropy growth against a fixed smooth reference on invariant energy sets -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Terminal
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}

theorem pair_rate (hf : RegularSlice f a m L) (hb : b.Folded)
    (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z) (hk : W.pair.Bounded K)
    (hi : Integrable F) (hp : ∀ᵐ V ∂volume, 0 ≤ F V) (hm : (∫ V, F V) ≤ 1)
    (ht : FiniteProduction W F f k) (hij : i ≠ j) :
    logPair W F (tensorDensity f) i j ≤ gainConstant m L b.betaTwo := by
  have hq := hf.square_finite hk hij hi
  have he := (Jump.Mask.one (W.particle hij)).log_le (ht.pair i j hij) hp
    (tensorDensity_pos hf.density.pos) hq
  simp only [one_mul] at he
  rw [logPair_eq _ _ _ hij]
  refine he.trans ?_
  rw [Jump.disintegrate hq]
  simp_rw [squareGainLog_integral hf.density W F hij]
  refine le_trans ?_ (mul_le_of_le_one_right (gainConstant_nonneg m L b.second_pos.le) hm)
  rw [← integral_const_mul]
  refine integral_mono_ae (squareGainLog_integrable hf hk hij hi) (hi.const_mul _) ?_
  filter_upwards [hp] with V hV
  rw [mul_comm _ (F V)]
  exact mul_le_mul_of_nonneg_left (uniform_square hf hb hγ hw _) hV

theorem fixed_rate (hf : RegularSlice f a m L) (hb : b.Folded)
    (hγ : VerySoft γ) (hw : ∀ z, W z ≤ full b γ z) (hk : W.pair.Bounded K)
    (hn : 2 ≤ n) (hS : Sector S R) (hx : Band volume S d M x)
    (hm : (∫ V, x V) ≤ 1) (k : Fin n) :
    entropyRate W x f (fun _ => 0) k ≤ gainConstant m L b.betaTwo / 2 := by
  have hl := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hf.bounds.floor_pos R) (show f v ∈ Icc _ _ from
      ⟨hf.bounds.local_floor hv,hf.bounds.upper_const v⟩)
  have ht := hS.finite_production hk hf.density hl hx k
  rw [entropyRate_eq ht (by simp),marginalMean]
  simp only [mul_zero,integral_zero,sub_zero]
  have hi := hx.integrable hS.measurable hS.finite
  refine (mul_le_mul_of_nonneg_left (pairs_mono (B := fun _ _ : Fin n =>
    gainConstant m L b.betaTwo) (fun _ _ hij =>
      pair_rate hf hb hγ hw hk hi hx.nonneg hm ht hij.ne)) (normalization_pos hn).le).trans ?_
  have he := twice_normalization (A := fun _ _ : Fin n => gainConstant m L b.betaTwo)
    hn (fun _ _ _ => rfl)
  linarith only [he]

theorem fixed_reference (hf : RegularSlice f a m L) (ht : 0 ≤ t) (hR : 0 ≤ R) :
    TimeReference (fun _ => f) (fun _ _ => 0) 0 t R
      (gaussianFloor (thermalScale a * m) (1 / (2 * a)) R) (thermalScale a * L) := by
  have h := hf.bounds
  refine ⟨ht,h.floor_pos R,(h.local_floor (norm_zero.trans_le hR)).trans (h.upper_const 0),
    fun _ _ => hf.density,hf.continuous.measurable.comp measurable_snd,measurable_const,
    fun _ _ v hv => ⟨h.local_floor hv,h.upper_const v⟩,
    fun _ _ _ _ => (abs_zero.trans_le h.upper_pos.le),?_⟩
  simp

end Continuation.Terminal
end FengWangKac.Boltzmann
