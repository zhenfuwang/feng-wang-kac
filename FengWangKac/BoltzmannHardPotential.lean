import FengWangKac.BoltzmannHardLow
import FengWangKac.BoltzmannLocalUnique

/-! # Entropy rate for cutoff hard potentials on the full configuration space -/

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

theorem GaussianCurve.hard_estimate (hu : GaussianCurve u T c C a A)
    (hq : SolvesCutoff (full b γ) u T) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A)
    (hX : LocalSolution (full b γ) (u 0) C a X) (ht : t ∈ Icc 0 T) :
    EntropyPair (X t) (tensorDensity (u t)) ∧
    normalizedEntropy (X t) (tensorDensity (u t)) ≤
      hardConstant b γ c C a A s * (n:ℝ)^(-kappa s) *
        exp (hardConstant b γ c C a A s * t * (log n)^(γ/2)) := by
  obtain ⟨_,_,_,hF,he⟩ := hu.localization (hard_local hb hγ) hn hX ht
  have hh := hu.hard_low hq hb hγ hγ' hn hs hs' ha ht
  have h := hu.bounds t ht
  let d := hardConstant b γ c C a A s
  let p := (n:ℝ)^(-kappa s)
  let E := exp (d * t * (log n)^(γ/2))
  have hd : 0 < d := h.hardConstant_pos hb γ s
  have hp : 0 ≤ p := by unfold p; positivity
  have hE : 1 ≤ E := Real.one_le_exp (mul_nonneg (mul_nonneg hd.le ht.1)
    (Real.rpow_nonneg (log_particles_pos hn).le _))
  have hw : tailError c C a A * exp (-2 * (n:ℝ)) ≤ tailError c C a A * p * E :=
    (mul_le_mul_of_nonneg_left (exponential_rate hn hs hs') h.tailError_pos.le).trans
      (le_mul_of_one_le_right (mul_nonneg h.tailError_pos.le hp) hE)
  refine ⟨hF,he.trans ((add_le_add hh hw).trans ?_)⟩
  rw [← add_mul,← add_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    (exp_pos _).le

/-- The envelope used in the solution class may differ from the reference bound. -/
theorem LocalSolution.hard_rate (hX : LocalSolution (full b γ) (u 0) C' a' X)
    (ha' : 0 < a') (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff (full b γ) u T)
    (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1) (hn : 2 ≤ n)
    (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    EntropyPair (X t) (tensorDensity (u t)) ∧
    normalizedEntropy (X t) (tensorDensity (u t)) ≤
      hardConstant b γ c C a A s * (n:ℝ)^(-kappa s) *
        exp (hardConstant b γ c C a A s * t * (log n)^(γ/2)) := by
  have hl := hard_local hb hγ
  have hy := hl.solution hn hu.initial
  rw [hX.unique hy ha' hu.initial.decay hl hn ht.1]
  exact hu.hard_estimate hq hb hγ hγ' hn hs hs' ha hy ht

/-- The cutoff hard-potential proposition. No normalization of the angular mass is needed. -/
theorem cutoff_hard_potential (hu : GaussianCurve u T c C a A)
    (hq : SolvesCutoff (full b γ) u T) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) :
    0 < hardConstant b γ c C a A s ∧
    ∃ X : ℝ → State n, LocalSolution (full b γ) (u 0) C a X ∧
      ∀ t ∈ Icc 0 T, EntropyPair (X t) (tensorDensity (u t)) ∧
        normalizedEntropy (X t) (tensorDensity (u t)) ≤
          hardConstant b γ c C a A s * (n:ℝ)^(-kappa s) *
            exp (hardConstant b γ c C a A s * t * (log n)^(γ/2)) := by
  have hx := (hard_local hb hγ).solution hn hu.initial
  exact ⟨(hu.bounds 0 (left_mem_Icc.mpr hu.time)).hardConstant_pos hb γ s,_,hx,
    fun _ ht => hu.hard_estimate hq hb hγ hγ' hn hs hs' ha hx ht⟩

end FengWangKac.Boltzmann
