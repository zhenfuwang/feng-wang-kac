import FengWangKac.BoltzmannHSUqStep

/-! # Schwartz convergence from one uniform norm and a higher bound -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Partial.Smoothing
open Appendix Appendix.ClassicalUpgrade Appendix.ClassicalUpgrade.HigherOrder
open Appendix.ClassicalUpgrade.HigherOrder.Spacetime
open Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {v w x y z ξ η ξ' η' : Velocity} {f g : Velocity → ℝ}
variable {u : ℝ → Velocity → ℝ} {H J : ℝ → ℝ}
variable {A B C D E K L M R T a c m r t s δ ε ρ τ γ : ℝ}
variable {ν₀ l : ℝ} {β : ℝ → ℝ} {b : Angular} {X : Spin}
variable {p q p' q' : ℝ}

variable {h α μ σ : ℝ}

open Decay
variable {n k j i : ℕ} {d : ℕ} {X₀ : Frame} {u₀ : Velocity}
variable {xs ys zs : List Velocity}

variable {u' w₁ w₂ : ℝ → Velocity → ℝ} {f₁ f₂ g₁ g₂ : Velocity → ℝ}
variable {L₁ L₂ M₁ M₂ : ℝ} {I : Set ℝ}
variable {φ : ℕ → ℕ} {S : Viscosity.Scheme b γ f}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
theorem step_control (hM : 0 ≤ M) (hε : 0 < ε) (d : ℕ) :
    ∃ δ > (0:ℝ), ∀ ⦃f⦄, Shape 0 d δ f → Shape 0 (d+2) M f → Shape 0 (d+1) ε f := by
  let r := min (1/2:ℝ) (ε/(2*(M+1)))
  have hr : 0 < r := by unfold r; positivity
  have hr' : r ≤ 1/2 := min_le_left _ _
  have hr'' : M*r ≤ ε/2 := by
    have hl := (le_div_iff₀ (show 0 < 2*(M+1) by positivity)).mp
      (show r ≤ ε/(2*(M+1)) from min_le_right _ _)
    linarith only [hl,hr]
  let δ := r*ε/4
  have hδ : 0 < δ := by unfold δ; positivity
  have he : 2*δ ≤ r*(ε-M*r) := by
    unfold δ
    linarith only [mul_le_mul_of_nonneg_left hr'' hr.le]
  refine ⟨δ,hδ,?_⟩
  intro f hδ' hm xs hw hn v
  have hs : tail 0 v = 1 := by simp [tail]
  rw [hs,mul_one]
  cases xs with
  | nil =>
    rw [factor,branch,mul_one]
    exact (hδ'.size.bound v).trans (by unfold δ; nlinarith)
  | cons x xs =>
    obtain ⟨hx,hxs⟩ := fits_cons.mp hw
    have hl : xs.length ≤ d := Nat.le_of_succ_le_succ hn
    have hf := factor_nonneg xs
    rw [branch,factor,mul_comm ‖x‖,← mul_assoc]
    apply interpolate_first (M := M*Spacetime.factor xs) (δ := δ*Spacetime.factor xs)
      hr hr' (mul_nonneg hM hf) (mul_nonneg hδ.le hf) _ _ _ hx
    · linarith only [mul_le_mul_of_nonneg_right he hf]
    · intro y
      simpa only [tail,pow_zero,inv_one,mul_one] using hδ' hxs hl y
    intro y hy
    have hb := hm (fits_cons.mpr ⟨hy,fits_cons.mpr ⟨hx,hxs⟩⟩) (Nat.succ_le_succ hn) v
    rw [branch,branch,factor,factor,hs,mul_one] at hb
    exact hb.trans_eq (by ring)

theorem order_control (hM : 0 ≤ M) (hε : 0 < ε) (d : ℕ) :
    ∃ δ > (0:ℝ), ∀ ⦃f⦄, (∀ v, |f v| ≤ δ) → Shape 0 (d+1) M f → Shape 0 d ε f := by
  induction d generalizing ε with
  | zero =>
    refine ⟨ε,hε,fun f hf _ xs _ hn v => ?_⟩
    have he := List.length_eq_zero_iff.mp (Nat.eq_zero_of_le_zero hn)
    simpa [he,branch,factor,tail] using hf v
  | succ d ih =>
    obtain ⟨δ,hδ,hd⟩ := step_control hM hε d
    obtain ⟨r,hr,hh⟩ := ih hδ
    exact ⟨r,hr,fun {_} hf hm => hd (hh hf (hm.mono le_rfl (by omega) le_rfl)) hm⟩

theorem weighted_control (hM : 0 ≤ M) (hε : 0 < ε) (k d : ℕ) :
    ∃ δ > (0:ℝ), ∀ ⦃f⦄, (∀ v, |f v| ≤ δ) → Shape (2*k) (d+1) M f → Shape k d ε f := by
  let L := ε^2/(M+1)
  have hL : 0 < L := by unfold L; positivity
  have hl : L*M ≤ ε^2 :=
    (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hL.le).trans_eq
      (div_mul_cancel₀ _ (by positivity : M+1 ≠ 0))
  obtain ⟨δ,hδ,he⟩ := order_control hM hL d
  refine ⟨δ,hδ,?_⟩
  intro f hh hm xs hw hn v
  have hu := he hh (hm.mono (Nat.zero_le _) le_rfl le_rfl) hw hn v
  have hi := hm hw (hn.trans (Nat.le_succ _)) v
  rw [show tail 0 v = 1 by simp [tail],mul_one] at hu
  have ht : tail (2*k) v = tail k v^2 := by simp [tail,mul_comm 2 k,pow_mul]
  have hf := factor_nonneg xs
  have hv := tail_pos k v
  have hb := mul_le_mul hu hi (abs_nonneg _) (mul_nonneg hL.le hf)
  rw [ht] at hb
  refine le_of_sq_le_sq ?_ (by positivity)
  calc
    _ ≤ (L*M)*(Spacetime.factor xs*tail k v)^2 := by linarith only [hb]
    _ ≤ ε^2*(Spacetime.factor xs*tail k v)^2 :=
      mul_le_mul_of_nonneg_right hl (sq_nonneg _)
    _ = _ := by ring

end Continuation.Partial.Smoothing
end FengWangKac.Boltzmann
