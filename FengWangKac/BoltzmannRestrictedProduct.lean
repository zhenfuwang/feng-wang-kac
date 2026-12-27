import FengWangKac.BoltzmannExhaustion

/-! # Product initial data and entropy under restriction without renormalization -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B : ℝ → ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {X Y : ℝ → State n} {C' a' : ℝ}
variable {g : Velocity → ℝ} {d m l r δ q : ℝ}

theorem restrict_product (hx : ⇑x =ᵐ[volume] tensorDensity f) (K : ℝ) :
    ⇑(restrictEnergy K x) =ᵐ[volume] (lowEnergy K n).indicator (tensorDensity f) := by
  filter_upwards [restrictEnergy_ae K x,hx] with V hv he
  by_cases ht : V ∈ lowEnergy K n <;> simp [hv,ht,he]

theorem restrict_exchangeable (hx : ⇑x =ᵐ[volume] tensorDensity f) (K : ℝ) :
    ExchangeableDensity (restrictEnergy K x) := by
  have hh := restrict_product hx K
  intro ρ
  filter_upwards [hh,(relabel_measurePreserving ρ).quasiMeasurePreserving.ae hh] with V hv hr
  have he : FengWangKac.energy (V ∘ ρ) = FengWangKac.energy V :=
    Equiv.sum_comp ρ (fun i => bracket (V i)^2)
  refine hr.trans (Eq.trans ?_ hv.symm)
  change (lowEnergy K n).indicator (tensorDensity f) (V ∘ ρ) = _
  simp only [Set.indicator,lowEnergy,mem_setOf_eq,he,tensorDensity_permute]

theorem restrict_band (hx : ⇑x =ᵐ[volume] tensorDensity f) (hf : PositiveDensity f)
    (h : TwoGaussians f c C a A) (K : ℝ) :
    ∃ d M, Band volume (lowEnergy K n) d M (restrictEnergy K x) := by
  let R := √(K*n)
  let B := max |log (gaussianFloor c A R)| |log C|
  have hb : 0 ≤ (n:ℝ)*B := mul_nonneg (Nat.cast_nonneg _) ((abs_nonneg _).trans (le_max_left _ _))
  have hl : ∀ v, ‖v‖ ≤ R → |log (f v)| ≤ B := fun v hv =>
    log_bound (h.floor_pos R) ⟨h.local_floor hv,h.upper_const v⟩
  refine ⟨_,_,exp_pos (-(n*B)),exp_le_exp.mpr (neg_le_self hb),(Lp.memLp _).1,?_⟩
  filter_upwards [restrict_product hx K] with V hv
  rw [hv]
  constructor
  · intro ht
    rw [indicator_of_mem ht]
    exact tensor_floor (lowEnergy_sector K n) hf hl ht
  exact fun ht => indicator_of_notMem ht _

theorem restrict_entropy (x : State n) (G : Configuration n → ℝ) (K : ℝ) :
    normalizedEntropy (restrictEnergy K x) G =
      (n:ℝ)⁻¹ * retained (lowEnergy K n) (entropyDensity x G) := by
  unfold normalizedEntropy retained
  refine congrArg ((n:ℝ)⁻¹ * ·) (integral_congr_ae ?_)
  filter_upwards [restrictEnergy_ae K x] with V hv
  by_cases ht : V ∈ lowEnergy K n <;> simp [entropyDensity,hv,ht]

theorem restrict_entropy_limit (hn : 2 ≤ n) (hi : Integrable (entropyDensity x G)) :
    Tendsto (fun m : ℕ => normalizedEntropy (restrictEnergy m x) G)
      atTop (𝓝 (normalizedEntropy x G)) := by
  simp_rw [restrict_entropy]
  exact tendsto_const_nhds.mul (retained_limit hn hi)

end FengWangKac.Boltzmann
