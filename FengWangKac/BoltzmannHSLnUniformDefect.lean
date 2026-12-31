import FengWangKac.BoltzmannHSLnGlobal

/-! # Collision defect without kernel weights for a family of angular laws -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



open Relaxation

theorem missing_le (h : ∀ x, b x ≤ b' x) (n : ℕ) :
    missing (unfolded b') n ≤ missing (unfolded b) n := by
  refine integral_mono (omitted_int _ _ _) (omitted_int _ _ _) (fun σ => ?_)
  refine sub_le_sub_left (min_le_min le_rfl
    (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))) _
  exact div_le_div_of_nonneg_right (add_le_add (h _) (h _)) zero_le_two

theorem defect_vanish {laws : ℕ → Angular} {gammas : ℕ → ℝ}
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hs : ∀ n, ∃ c C a A L, LogSlice (seq n) c C a A L)
    (hm : ∀ n, moment 3 (seq n) ≤ M)
    (hl : ∀ n, (laws n).Folded) (he : ∀ n x, b x ≤ laws n x)
    (hγ : ∀ n, VerySoft (gammas n))
    (hd : Tendsto (fun n => dissipationRate (laws n) (gammas n) (seq n)) atTop (𝓝 0)) :
    Tendsto (fun j => defect (seq j)) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ ha => Eventually.of_forall fun _ => ha.trans_le (defect_nonneg _),
    fun a ha => ?_⟩
  have h := ((missing_limit (mild_kernel hb (hγ 0))).add
    ((stepSize_limit 1).mul_const (surface.real univ * (18*M)))).const_mul 2
  rw [zero_mul,add_zero,mul_zero] at h
  obtain ⟨n,hn⟩ := (h.eventually (gt_mem_nhds ha)).exists
  let ε := stepSize 1 n
  have hε : 0 < ε := (stepSize_range zero_lt_one n).1
  let K := 2*(missing (unfolded b) n + ε*(surface.real univ * (18*M)))
  have hk : K < a := hn
  have hr := ((hd.const_mul 4).const_mul (n/ε)).const_add K
  rw [mul_zero,mul_zero,add_zero] at hr
  filter_upwards [hr.eventually (gt_mem_nhds hk)] with j hj
  obtain ⟨_,_,_,_,_,hf⟩ := hs j
  obtain ⟨hi,hi'⟩ := unfolded_dissipation hf (hl j) (hγ j)
  have hx := small_defect hf (hm j) hi (hγ j) n hε
  rw [hi'] at hx
  exact hx.trans_lt (lt_of_le_of_lt (add_le_add
    (mul_le_mul_of_nonneg_left (add_le_add (missing_le (he j) n) le_rfl) zero_le_two)
    le_rfl) hj)

end Continuation.Viscosity
end FengWangKac.Boltzmann
