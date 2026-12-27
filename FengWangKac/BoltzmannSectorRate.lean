import FengWangKac.BoltzmannCutoffReference
import FengWangKac.FiniteTime

/-! # A quantitative bound uniform in the invariant energy sector -/

noncomputable section
open MeasureTheory Real Set Filter

namespace FengWangKac.Boltzmann

open JointEntropyPair Sharp
variable {n j k m : ℕ} {F : Configuration n → ℝ} {f : Velocity → ℝ}
variable {W : Rate} {hf : PositiveDensity f} {a A c C s L : ℝ}
variable {i l : Fin n}
open scoped ENNReal
variable {R T t : ℝ} {u : ℝ → Velocity → ℝ} {S : Set (Configuration n)}
variable {x : State n} {d M : ℝ} {b : Angular}

namespace Sector

theorem entropy_pair (hs : Sector S R) (hf : PositiveDensity f)
    (hg : TwoGaussians f c C a A) (hx : Band volume S d M F) (hm : (∫ V, F V) = 1) :
    EntropyPair F (tensorDensity f) := by
  have hb := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hg.floor_pos R) (show f v ∈ Icc (gaussianFloor c A R) C from
      ⟨hg.local_floor hv,hg.upper_const v⟩)
  exact ⟨hx.nonneg,ae_of_all _ (tensorDensity_pos hf.pos),hm,tensorDensity_mass_one hf.mass,
    (hx.memLp hs.measurable hs.finite).integrable_mul (hs.log_ratio_L2 hf hb hx)⟩

theorem frequency_at (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hf : PositiveDensity f) (hg : TwoGaussians f c C a A)
    (hx : Band volume S d M F) (hm : (∫ V, F V) = 1) (he : ExchangeableDensity F)
    (hp : 0 < s) (hp' : 2*s ≤ 1) (ha : s < a/A) (k : Fin n) :
    0 ≤ normalizedEntropy F (tensorDensity f) ∧
    production W F f k ≤ productionConstant c C a A s * L *
      (normalizedEntropy F (tensorDensity f) + (n:ℝ) ^ (-kappa s)) := by
  have hF := hs.entropy_pair hf hg hx hm
  have hb := fun v (hv : ‖v‖ ≤ R) =>
    log_bound (hg.floor_pos R) (show f v ∈ Icc (gaussianFloor c A R) C from
      ⟨hg.local_floor hv,hg.upper_const v⟩)
  exact ⟨hF.entropy_nonneg,bounded_production he hF hf hg hn hw hp hp' ha
    (hs.finite_production hw hf hb hx k)⟩

theorem matched_rate (hs : Sector S R) (hn : 2 ≤ n) (hw : W.pair.Bounded L)
    (hu : GaussianCurve u T c C a A) (hq : SolvesCutoff W u T)
    (hx : Band volume S d M x) (hm : (∫ V, x V) = 1) (he : ExchangeableDensity x)
    (hp : 0 < s) (hp' : 2*s ≤ 1) (ha : s < a/A) (ht : t ∈ Icc 0 T) :
    let H := fun r => normalizedEntropy ((particleForm hn hw).flow r x) (tensorDensity (u r))
    let p := (n:ℝ) ^ (-kappa s)
    H t + p ≤ (H 0 + p) * exp (productionConstant c C a A s * L * t) := by
  intro H p
  let k : Fin n := ⟨0,by omega⟩
  let g := fun r => production W ((particleForm hn hw).flow r x) (u r) k
  have hb := fun r (hr : r ∈ Icc 0 t) => hs.frequency_at hn hw
    (hu.density r ⟨hr.1,hr.2.trans ht.2⟩) (hu.bounds r ⟨hr.1,hr.2.trans ht.2⟩)
    (hs.flow_band hn hw hx hr.1) ((hs.flow_mass hn hw hx hr.1).trans hm)
    (flow_exchangeable hn hw hr.1 he) hp hp' ha k
  have hi := fun r (hr : r ∈ Icc 0 t) =>
    hs.matched_balance hn hw (hu.reference hw hq R) hx he le_rfl k le_rfl hr.1 (hr.2.trans ht.2)
  refine integral_gronwall (y := fun r => H r + p) (g := g) ht.1
    (mul_nonneg (productionConstant_pos _ _ _ _ hp).le hw.nonneg)
    (hi t ⟨ht.1,le_rfl⟩).1 (fun r hr =>
      add_nonneg (hb r hr).1 (Real.rpow_nonneg (by positivity) _)) ?_ ?_
  · intro r hr
    have hh : (∫ z in (0:ℝ)..r, g z) = H r - H 0 := (hi r hr).2
    rw [hh]
    linarith
  · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
    exact (hb r ⟨hr.1.le,hr.2⟩).2

end Sector
end FengWangKac.Boltzmann
