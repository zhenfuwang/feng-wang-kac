import FengWangKac.BoltzmannCorrectedInitial

/-! # Optimized finite-time estimate on the low-energy component -/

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

def hardGrowth (b : Angular) (γ c C a A s : ℝ) :=
  growthFactor b γ c C a A s (tailLevel C a) * radiusScale a ^ (γ/2)

def hardConstant (b : Angular) (γ c C a A s : ℝ) :=
  max (initialFactor b c C a A + tailError c C a A) (hardGrowth b γ c C a A s)

theorem TwoGaussians.hardConstant_pos (h : TwoGaussians f c C a A) (hb : b.Cutoff)
    (γ s : ℝ) : 0 < hardConstant b γ c C a A s :=
  (add_pos (h.initialFactor_pos hb) h.tailError_pos).trans_le (le_max_left _ _)

theorem GaussianCurve.hard_low (hu : GaussianCurve u T c C a A)
    (hq : SolvesCutoff (full b γ) u T) (hb : b.Cutoff) (hγ : 0 < γ) (hγ' : γ ≤ 1)
    (hn : 2 ≤ n) (hs : 0 < s) (hs' : 2*s ≤ 1) (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    let K := tailLevel C a
    let y := ((hard_local hb hγ).form hn (pairCap K n)).flow t (hu.initial.low n)
    normalizedEntropy y (tensorDensity (u t)) ≤
      initialFactor b c C a A * (n:ℝ)^(-kappa s) *
        exp (hardConstant b γ c C a A s * t * (log n)^(γ/2)) := by
  intro K y
  let R := hardRadius a n
  let D := max (2*R^2) (pairCap K n)
  have hD : pairCap K n ≤ D := le_max_right _ _
  have hd : 2*R^2 ≤ D := le_max_left _ _
  have h₀ := left_mem_Icc.mpr hu.time
  have hf := hu.density 0 h₀
  have hg := hu.bounds 0 h₀
  have hx := hu.initial.low_law hf hg hn
  have hK : 0 ≤ K := (tailLevel_pos hg.upper_pos hg.decay).le
  have hy : (particleForm hn (hard_bounded hb hγ D)).flow t (hu.initial.low n) = y :=
    hx.flow_cap (hard_local hb hγ) hn ht.1 hD
  have h := hx.corrected_gronwall hn hu hq hb hγ hγ' (hardRadius_lower hg.decay hn)
    hK hd hD hs hs' ha ht
  rw [← hy]
  refine h.trans (mul_le_mul (hu.initial.corrected_initial hf hg hb hn hs hs')
    (exp_le_exp.mpr ?_) (exp_pos _).le
    (mul_nonneg (hg.initialFactor_pos hb).le (by positivity)))
  rw [hardRadius_power hg.decay hn,← mul_assoc,mul_right_comm]
  exact mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_right _ (hardGrowth b γ c C a A s)) ht.1)
    (Real.rpow_nonneg (log_particles_pos hn).le _)

end FengWangKac.Boltzmann
