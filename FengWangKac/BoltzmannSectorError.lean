import FengWangKac.BoltzmannDensityProjection

/-! # A uniform cutoff error on each fixed energy sector -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann


variable {n : ℕ} {i j k : Fin n} {W W' : Rate} {F G : Configuration n → ℝ}
variable {b : Angular} {f : Velocity → ℝ} {u : ℝ → Velocity → ℝ}
variable {γ L M K R D t s c C a A T : ℝ} {B τ r l δ θ : ℝ} {x y : State n}
variable {S : Set (Configuration n)}
open scoped ENNReal
variable {p : Pair} {σ ω : Direction} {V Ξ : Configuration n} {ε : ℝ}
variable {g : ℝ → ℝ} {v w ξ η : Velocity}
variable {μ : Measure Velocity} {ν : Measure Velocity} {ρ : ℝ} {I : Finset (Fin n)}
open JointEntropyPair Sharp
variable {P : Velocity → ℝ} {B' : ℝ}
variable {e : Direction} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {π₀ : Measure Pair} {φ : Velocity → E}
variable {m d₀ ρ₀ : ℝ} {U : Velocity → ℝ}
variable {d e' : Direction} {z : Velocity}
variable {q : Velocity → ℝ} {φ₁ φ₂ : Velocity → ℂ}
variable {b₁ b₂ b₃ : Angular} {ψ : Velocity → ℝ}
variable {H : Velocity → ℝ} {x₁ y₁ : ℝ}
variable {α ν₀ β₀ μ₀ θ₀ a₀ b₀ : ℝ} {β : ℝ → ℝ}
variable {h : Velocity → ℝ} {p' : Pair}
open Sums
open Sharp.Rosenthal
variable {Z Y : Configuration n → ℝ} {B₀ : ℝ} {J : Pair → ℝ}
variable {ζ : Fin n → Fin n → Configuration n → ℝ}

theorem LogSlice.density_cut_error (h : LogSlice f c C a A L) (he : GoodCut b ε)
    (hγ : VerySoft γ) (v : Velocity) :
    |softQ b γ f v - projection (cutoff b γ ε) f v * f v| ≤ densityCutError L C a γ b ε := by
  have hc := collisionScale_nonneg h.logControl.nonneg h.bounds.decay C
  have hh := half_pos h.bounds.decay
  have hw := cutoff_frequency he.folded (show γ ≤ 0 by linarith only [hγ.2]) he.range.1 he.range.2
  have hx := (weightedRadial_mean hh hγ v).scale (mul_nonneg hc (angleTail_nonneg b ε))
  have hy := (weightedRadial_near hh hγ he.range.1 v).scale
    (mul_nonneg two_pos.le (mul_nonneg hc b.second_pos.le))
  have hi := h.density_finite he.folded (W := full b γ) (fun _ => le_rfl) hγ v
  have hj := h.density_finite he.folded (cutoff_le b γ ε) hγ v
  rw [softQ,← angularProjection_eq h.density h.continuous (cutoff_axial _ _ _) hw,
    ← densityProjection_eq,← densityProjection_eq,← integral_sub hi hj,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hx.add hy).integrable ?_).trans (hx.add hy).le
  filter_upwards with w
  rw [Real.norm_eq_abs]
  refine (h.density_error he γ v w).trans_eq ?_
  by_cases hm : w ∈ Metric.closedBall v ε
  · rw [indicator_of_mem hm,indicator_of_mem hm]
    unfold weightedRadial
    ring
  rw [indicator_of_notMem hm,indicator_of_notMem hm]
  unfold weightedRadial
  ring

theorem LogSlice.relative_error (h : LogSlice f c C a A L) (he : GoodCut b ε)
    (hγ : VerySoft γ) (hδ : 0 ≤ δ) (hd : densityCutError L C a γ b ε ≤ δ*gaussianFloor c A R)
    (hv : ‖v‖ ≤ R) :
    |projection (cutoff b γ ε) f v - softQ b γ f v / f v| ≤ δ := by
  rw [abs_sub_comm,div_sub' (h.density.pos v).ne',abs_div,abs_of_pos (h.density.pos v),
    div_le_iff₀ (h.density.pos v)]
  rw [mul_comm (f v)]
  exact (h.density_cut_error he hγ v).trans
    (hd.trans (mul_le_mul_of_nonneg_left (h.bounds.local_floor hv) hδ))

theorem SectorLaw.marginal_bound (hx : SectorLaw S x) (hs : Sector S R)
    (hk : ∀ v, ‖v‖ ≤ R → |P v| ≤ δ) (k : Fin n) : |marginalMean x k P| ≤ δ := by
  rw [marginalMean,← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le (hx.integrable.mul_const δ) ?_).trans_eq ?_
  · filter_upwards [hx.nonneg,hx.support] with V hv hh
    by_cases hz : x V = 0
    · simp [hz]
    rw [norm_mul,Real.norm_of_nonneg hv,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hk _ (hs.bounded V (hh hz) k)) hv
  rw [integral_mul_const,hx.mass,one_mul]

theorem GoodCut.part (he : GoodCut b ε) (hγ : VerySoft γ) :
    SoftPart b γ (Boltzmann.cutoff b γ ε) (frequencyBound b γ ε) := by
  have hh : γ ≤ 0 := by linarith only [hγ.2]
  exact ⟨he.folded,hγ.1.le,hh,cutoff_le _ _ _,cutoff_axial _ _ _,
    cutoff_frequency he.folded hh he.range.1 he.range.2⟩

end FengWangKac.Boltzmann
