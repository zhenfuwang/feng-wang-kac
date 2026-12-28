import FengWangKac.BoltzmannLongRelaxation

/-! # The uniform entropy limit and fixed-order marginal convergence -/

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

/-- The index convention below extends the sequence by zero before the first admissible size. -/
def marginalDistance (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ)
    (j n : ℕ) (t : ℝ) :=
  if hj : j ≤ n then ∫ V, |marginalDensity hj (Z n t) V - tensorDensity (u t) V| else 0

theorem marginal_limit (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (he : UniformlySmall (entropyAt (particles hf hb hγ) u))
    {j : ℕ} (hj : 0 < j) :
    Tendsto (supremum (marginalDistance (particles hf hb hγ) u j)) atTop (𝓝 0) := by
  apply UniformlySmall.limit
  · intro ε hε
    have hp : 0 < 2*(j:ℝ) := by positivity
    filter_upwards [eventually_ge_atTop 2,eventually_ge_atTop j,
      he (ε^2/(2*j)) (by positivity)] with n hn hjn hn' t ht
    rw [marginalDistance,dif_pos hjn]
    have h := (law hf hb hγ hn ht).symmetric.sharp_pinsker (finite hu hf hb hγ hn ht)
      (hu.density ht) hj hjn
    refine h.trans ((sqrt_le_sqrt (mul_le_mul_of_nonneg_left (hn' t ht) hp.le)).trans_eq ?_)
    rw [mul_div_cancel₀ _ hp.ne',sqrt_sq hε.le]
  filter_upwards [eventually_ge_atTop j] with n hn
  rw [marginalDistance,dif_pos hn]
  exact integral_nonneg fun _ => abs_nonneg _

structure UniformChaos (Z : ∀ n, ℝ → State n) (u : ℝ → Velocity → ℝ) : Prop where
  finite : ∀ n, 2 ≤ n → ∀ t, 0 ≤ t → EntropyPair (Z n t) (tensorDensity (u t))
  uniform : UniformlySmall (entropyAt Z u)
  limit : Tendsto (supremum (entropyAt Z u)) atTop (𝓝 0)
  marginals : ∀ j, 0 < j → Tendsto (supremum (marginalDistance Z u j)) atTop (𝓝 0)

theorem transfer (hu : Regular b γ u) (hf : LogSlice (u 0) c C a A L)
    (hb : PowerAngles b β ν₀ θ l D) (hγ : VerySoft γ) (hg : Stationary g d M a' A')
    (hr : Relaxes u g) (hl : UniformFloor u) :
    let Z := particles hf hb.folded hγ
    (∀ n, 2 ≤ n → WeakMaster b γ (u 0) C a (fun t => Z n t)) ∧ UniformChaos Z u := by
  have he := uniform hu hf hb hγ hg hr hl
  refine ⟨?_,fun _ hn _ ht => finite hu hf hb.folded hγ hn ht,he,he.limit ?_,
    fun _ hj => marginal_limit hu hf hb.folded hγ he hj⟩
  · intro n hn
    simp only [particles,dif_pos hn]
    exact hf.datum.weak_master hn hb.folded hγ.1.le hγ.nonpos
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (finite hu hf hb.folded hγ hn le_rfl).entropy_nonneg

end LongTime

end FengWangKac.Boltzmann
