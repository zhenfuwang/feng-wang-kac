import FengWangKac.SharpDifferencePower
import FengWangKac.SharpBalanceEighth
import FengWangKac.OrderedInitialNorm

/-! # Uniform bounds over all coordinate words of a prescribed length -/

noncomputable section
open MeasureTheory Real Finset Metric
open scoped ContDiff InnerProductSpace
namespace FengWangKac.Sharp.Difference
open Higher HigherBernstein Bernstein Common

variable {l L G H c Q A B C h η : ℝ} {q m n : ℕ}
  {u s f g : Velocity → ℝ} {φ : Velocity → Velocity} {v w z : Velocity}

variable {X R E : ℝ}

theorem component (hφ : ContDiff ℝ ∞ φ) (i : Fin 3) :
    ContDiff ℝ ∞ (fun v => φ v i) :=
  (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff.comp hφ

theorem components {p : Velocity} (hp : ∀ i, |p i| ≤ A) : ‖p‖ ≤ 3 * A := by
  refine OrderedInitial.coordinate_bound (fun i => ?_)
  simpa [basis,EuclideanSpace.inner_single_right] using hp i

theorem score_jet (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (I : Word) (i : Fin 3) :
    Jet (I.length+1) (fun x : Sample l L G H c Q =>
      partialD I (fun z => First.phi x.g x.now.ref z i)) := by
  refine ⟨fun x => ?_,Sample.relative_score hl hL G H hc hQ I i,fun k => ?_⟩
  · exact HigherBernstein.smooth (component
      (Balance.phi_cont x.smooth x.now.smooth x.nonneg x.now.positive) i) I
  exact Sample.relative_score hl hL G H hc hQ (k::I) i

theorem score_pointwise (hl : 0 < l) (hL : 0 < L) (G H : ℝ) (hc : 0 < c)
    (hQ : 0 < Q) (hq : 0 < q) (m : ℕ) :
    ∃ C ≥ (1:ℝ), ∀ (x : Sample l L G H c Q) (X : ℝ), 1 ≤ X → x.now.h⁻¹ ≤ X^q →
      ∀ v (I : Word), I.length = m → ∀ i : Fin 3,
        |partialD I (fun z => First.phi x.g x.now.ref z i) v| ≤
          C * X / x.now.h^(m+1) / root x.sum q v := by
  choose D _ hd using fun p : (Fin m → Fin 3) × Fin 3 =>
    (score_jet hl hL G H hc hQ (List.ofFn p.1) p.2).pointwise hl hL hc hQ hq
  obtain ⟨C,hC⟩ := (Set.finite_range D).bddAbove
  refine ⟨max 1 C,le_max_left _ _,fun x X hX hx v I hi i => ?_⟩
  subst m
  have hp := x.now.small
  have hb := hd (I.get,i) x X hX hx v
  simp only [List.ofFn_get] at hb
  rw [le_div_iff₀ (root_pos _ _ _),le_div_iff₀ (by positivity)]
  apply le_trans _ (mul_le_mul_of_nonneg_right
    ((hC (Set.mem_range_self (I.get,i))).trans (le_max_right 1 C)) (zero_le_one.trans hX))
  rw [mul_right_comm,mul_comm _ (root x.sum q v),mul_comm _ (x.now.h^(I.length+1))]
  exact hb

end FengWangKac.Sharp.Difference
