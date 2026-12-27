import FengWangKac.SharpSquareDivergence
import FengWangKac.KacWeakUniqueness

/-! # Failure of a uniform global square estimate at any sufficiently late time -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology InnerProductSpace

namespace FengWangKac.Sharp.Square

variable {n : ℕ} {P : ℝ → Configuration n → ℝ} {F : Configuration n → ℝ}
  {u : ℝ → Velocity → ℝ} {f g : Velocity → ℝ} {x e : Velocity} {t l L : ℝ}

variable {a : InitialBounds}

def Failure (u : ℝ → Velocity → ℝ) : Prop :=
  ∃ T > (0:ℝ), ∀ t, T ≤ t → ∀ C : ℝ, ∀ᶠ n : ℕ in atTop,
    (∃ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P ∧
       P 0 = tensorDensity (u 0) ∧ UniqueWeakKacFrom P) ∧
    ∀ P : ℝ → Configuration n → ℝ, IsWeakKacSolution P → P 0 =ᵐ[volume] tensorDensity (u 0) →
      ENNReal.ofReal C < secondMoment (P t) (u t) ∧ ENNReal.ofReal C < chiSquare (P t) (u t)

theorem Growth.failure (h : Growth u) (hi : InitialDensity a (u 0))
    (hu : ∀ t, 0 ≤ t → PositiveDensity (u t)) : Failure u := by
  obtain ⟨B,hB,T,hT,hb⟩ := h
  refine ⟨T,hT,fun t ht C => ?_⟩
  have ht' := hT.le.trans ht
  filter_upwards [eventually_gt_atTop (0:ℕ),
    (tendsto_pow_atTop_atTop_of_one_lt hB).eventually (eventually_gt_atTop (|C|+1))]
    with n hn hC
  obtain ⟨P,hP,h₀,huniq,_⟩ := hi.exists_unique_weak_kac hn
  refine ⟨⟨P,hP,h₀,huniq⟩,?_⟩
  intro Q hQ hQ₀
  have hh := hb t ht Q hQ hQ₀
  have hc : |C| < B^n - 1 := lt_sub_iff_add_lt.mpr hC
  have hc' : 0 < B^n - 1 := (abs_nonneg _).trans_lt hc
  have he : ENNReal.ofReal C < ENNReal.ofReal (B^n - 1) :=
    (ENNReal.ofReal_lt_ofReal_iff hc').mpr ((le_abs_self _).trans_lt hc)
  exact ⟨he.trans_le ((ENNReal.ofReal_le_ofReal (sub_le_self _ zero_le_one)).trans hh),
    he.trans_le (chi_lower (hQ.integrable ht') (hQ.mass _ ht') (hu t ht')
      (one_le_pow₀ hB.le) hh)⟩

theorem no_uniform_square (hi : InitialDensity a (u 0)) (he₀ : ‖e‖ = 1)
    (hv : 2 < directional (u 0) e)
    (hp : ∀ t, 0 ≤ t → ∀ v, 0 ≤ u t v)
    (hc : ContinuousLandauC0 u) (hl : ContinuousLandauL1 u)
    (hs : ContDiffOn ℝ ∞ (Function.uncurry u) (Ioi 0 ×ˢ univ))
    (he : ∀ t, 0 < t → ∀ v,
      deriv (fun s => u s v) t = landauContraction (u t) (u t) v + 8 * π * u t v ^ 2) : Failure u := by
  have hb := local_norms_of_continuity hc hl
  obtain ⟨σ,h⟩ := (IsLandauSolution.of_local_norms hp hc.joint hs hb he).exists_frame
  have hloc : LocalLandauInputs a u := (h.upper_trace hi hs hb).local_inputs
  exact (growth_of_continuity hi he₀ hv hp hc hl hs he).failure hi
    hloc.positiveDensity

end FengWangKac.Sharp.Square
