import FengWangKac.BoltzmannHSUePrincipal

/-! # Integration of the general product estimate in radial variables -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Appendix.ClassicalUpgrade.HigherOrder
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
open Third
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

theorem through {ι : Type*} [MeasurableSpace ι] {π₀ : Measure ι} {F : ι → Velocity → ℝ}
    (h : Through π₀ F f) (xs : List Velocity) :
    Through π₀ (fun j => branch xs (F j)) (branch xs f) := by
  induction xs with
  | nil => exact h
  | cons _ _ ih => exact through_inc ih _

theorem Holder.radial (hf : Holder 8 α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hw : Fits xs h) (hn : xs.length = d+2+2)
    (hd : Background f L) (hm : ∀ w, branch xs f w ≤ branch xs f v)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hν : ν₀ ∈ Ioo (0:ℝ) 2) :
    branch xs (fun w => Decay.angularDrift γ f w s) v +
      (∫ X, penalty f (branch xs f) v s X ∂spinLaw γ) ≤
        (errorConstant d M*(weight ν₀ s * h^(target d α ν₀))) * Third.price γ := by
  have ht := through (paired_integral hd hγ hs) xs
  have hi : Expected volume (tail 8) polynomialMass := ⟨tail_int (by decide),le_rfl⟩
  have h₀ := hh.1
  have h₁ := weight_pos hs ν₀
  have h₂ := errorConstant_nonneg d M
  have hj := (hγ.spin_moment v (tail_continuous 8).measurable
    (fun w => (tail_pos _ _).le) (tail_one 8) hi).scale
      (by positivity : 0 ≤ errorConstant d M*(weight ν₀ s * h^(target d α ν₀)))
  have hl := penalty_int hd (branch_cont hf.cont _) (hf.high ha hh hw (by omega) hn.le).bound hγ v s
  rw [ht.eq v,← integral_add (ht.int v) hl]
  exact (integral_mono ((ht.int v).add hl) hj.integrable
    (hf.sample ha hh hw hn hd.nonneg hm hγ hs hν)).trans hj.le

def debit (d : ℕ) (α M c A h δ U : ℝ) :=
  compactFloor c A * (Third.mass*U -
    8192*(h/δ)*(budget 8 (d+2) M*h^(order (d+2) α))*polynomialMass)

open Continuation in
theorem Holder.angle (hf : Holder 8 α M (d+2) f)
    (ha : α ∈ Icc (0:ℝ) 1) (hh : h ∈ Ioc (0:ℝ) 1)
    (hw : Fits (x::xs) h) (hn : (x::xs).length = d+2+2)
    (hd : Background f L) (ht : TwoGaussians f c C a A)
    (hm : ∀ w, branch (x::xs) f w ≤ branch (x::xs) f v)
    (hγ : VerySoft γ) (hs : FoldAngle s) (hν : ν₀ ∈ Ioo (0:ℝ) 2) (hδ : 2*h ≤ δ) :
    (sweep*radius v^4*2)*branch (x::xs) (fun w => (1/2:ℝ)*Decay.angularDrift γ f w s) v ≤
      (sweep*radius v^4*(errorConstant d M*h^(target d α ν₀)*Third.price γ))*weight ν₀ s -
        (band δ).indicator (fun _ => debit d α M c A h δ (branch (x::xs) f v)) s := by
  have hR := radius_pos v
  have hS := sweep_pos
  have hu := mul_le_mul_of_nonneg_left (hf.radial ha hh hw hn hd hm hγ hs hν)
    (by positivity : 0 ≤ sweep*radius v^4)
  have hi :
      (band δ).indicator (fun _ => debit d α M c A h δ (branch (x::xs) f v)) s ≤
        sweep*radius v^4*(∫ X, penalty f (branch (x::xs) f) v s X ∂spinLaw γ) := by
    by_cases hB : s ∈ band δ
    · rw [indicator_of_mem hB]
      have hw' := fits_cons.mp hw
      rw [List.length_cons] at hn
      exact penalty_lower hd ht (branch_cont hf.cont _)
        (hf.high ha hh hw'.2 (by omega) (by omega)).bound hm hw'.1 hh.1 hγ hs hδ hB.1.le
    rw [indicator_of_notMem hB]
    exact mul_nonneg (by positivity) (integral_nonneg (penalty_nonneg hd.nonneg hm s))
  rw [branch_scale]
  linarith only [hu,hi]

end Appendix.ClassicalUpgrade.HigherOrder
end FengWangKac.Boltzmann
