import FengWangKac.SharpBalanceCentered
import FengWangKac.SharpBalanceScalar
import FengWangKac.SharpBalanceIdentity

/-! # Differential inequality for the shifted first marginal entropy -/

noncomputable section
open MeasureTheory Real Finset
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Balance
open DualFlux

variable {N r : ℕ} {l L G H p M B D : ℝ} {f g ψ : Velocity → ℝ}
  {P R : Configuration N → ℝ} {A : Configuration N → Configuration N}
  {φ X Y : Velocity → Velocity}

open Cross

variable {K a b d c Q I C : ℝ}

def rateCost (l L G H M K d c Q C : ℝ) (r : ℕ) :=
  combined (centeredCost l L G H M r * K) (mixedCost d G l L c Q)
    (transportCost l L G H c Q) (meanCost l L G H * expCost c Q 0)
    (C * expCost c Q (2+C))

theorem rateCost_nonneg (l L G H M K d c Q C : ℝ) (r : ℕ) :
    0 ≤ rateCost l L G H M K d c Q C r := combined_nonneg _ _ _ _ _

theorem rate (h : Frame l L G H p M r f P R A)
    (t : Observable P f g (First.phi g f) (firstAction g f))
    (hg : ContDiff ℝ ∞ g) (hf : ContDiff ℝ ∞ f)
    (hb : Integrable (fun v => bracket v^8 * g v))
    (hi : Integrable (fun v => ‖First.phi g f v‖^4) (h.profile.toPositiveDensity.law : Measure Velocity))
    (hj : Integrable (fun v => ‖First.phi g f v‖^8 * g v))
    (hK : 1 ≤ K) {W : Velocity → ℝ}
    (hw : DifferenceBound N r f g (First.phi g f) W (budget N K (firstAction g f)))
    (hd : 0 < d) (hd' : 2*d ≤ 1)
    (hc : 0 < c) (ht : Common.Tail (g+f) c Q) (hh : Hardy (g+f) I)
    (ha : LandauAnisotropicBounds f b a) (hs : 2 * √(2*d) * nearCost c Q I ≤ a/2)
    (hx : Measurable X) (hC : 0 < C)
    (he : ∀ v, ‖X v‖ ≤ C/N * exp ((2+C)*bracket v))
    (hy : ∀ v, Y v = f v • (meanFlux f v + X v)) :
    let B := rateCost l L G H M K d c Q C r
    let Z := √(firstAction g f)
    First.entropyRate P A g f Y ≤
      -(a/4)*Z^2 + B * √(First.entropy g f) * Z +
      B/N * (1+√(First.loss P f (shiftScore f A) p)) * (Z + 1/(N:ℝ)^2) := by
  have hm : Measurable (g+f) := (hg.continuous.add hf.continuous).measurable
  obtain ⟨md,id,bd⟩ := drift_action h t hf hm hc ht
  obtain ⟨ic,bc⟩ := column_action h t hm hc ht
  obtain ⟨ix,bx⟩ := error_action h t hm hc ht hx hC he
  have hz := centered h t hg hf hb hi hj hK hw
  have hq := coercive h t (hg.of_le (by simp)) (hf.of_le (by simp)) hb hd hd' hc ht hh ha hs
  have hu := scale_bounds h.two
  have hn : (0:ℝ) < N := by exact_mod_cast h.positive
  rw [identity h t hg hf hb hy hz.int md id ic ix]
  refine scalar_rate hn hu.1 hu.2 ha.lower_pos (sqrt_nonneg _) (sqrt_nonneg _)
    (sqrt_nonneg _) hz.bound ?_ bc bd bx
  rw [sq_sqrt (t.nonneg h.profile.toPositiveDensity)]
  exact hq

end FengWangKac.Sharp.Balance
