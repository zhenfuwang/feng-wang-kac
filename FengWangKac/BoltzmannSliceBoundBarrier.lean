import FengWangKac.BoltzmannSliceBoundContact

/-! # An exponential barrier requiring estimates only up to a prescribed height -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix
namespace SliceBound

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I m t : ℝ}
variable {f g : Velocity → ℝ} {v w x : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {n i : ℕ}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}

variable {A₀ a₀ X Y Z J N F H G ρ₀ θ z₀ d₀ ξ π₀ k μ γ' W : ℝ}
variable {z y h h₀ y' v' w' x' : Velocity} {ψ χ ψ' : Velocity → ℝ}
variable {σ e σ₀ e₀ : Direction}
variable {p : Pair} {ε₀ ι ϵ κ ν : ℝ}
variable {j q θ₀ h₁ P₀ c₀ C₀ ρ₁ ρ₂ η₀ μ₀ r₀ m₀ d₁ δ₀ σ₁ σ₂ : ℝ}
variable {B₀ D₀ X₀ K₀ s₀ t₀ T₀ τ₀ b₀ ℓ α₀ : ℝ}
variable {n₀ n₁ : ℕ}
open Partial Relaxation Fisher.LocalCap
variable {b' : Angular} {γ₂ τ₁ Y₀ Z₀ j₀ : ℝ}

theorem barrier (hu : LogSolution b γ u T c C a A L) (hb : b.Folded) (hγ : VerySoft γ)
    (hs : s ∈ Icc 0 T) (hM : 0 < M) (hd : 0 ≤ d)
    (hi : ∀ v, u s v < M)
    (h : ∀ r ∈ Ioc s T, ∀ w, (∀ y, u r y ≤ u r w) →
      M ≤ u r w → u r w ≤ exp (d*T)*M → softQ b γ (u r) w < d*u r w) :
    ∀ t ∈ Icc s T, ∀ v, u t v ≤ exp (d*T)*M := by
  intro t ht v
  by_contra! hv
  have hx (p : ℝ) (hp : p ≤ T) : exp (d*p)*M ≤ exp (d*T)*M :=
    mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_left hp hd)) hM.le
  obtain ⟨r,hr,w,hw,hu'⟩ := shifted_contact hu hs hM hd hi ht
    ((hx _ ((sub_le_self _ hs.1).trans ht.2)).trans hv.le)
  have htr : s+r ∈ Ioc s T := ⟨lt_add_of_pos_right _ hr.1,by linarith only [hr.2]⟩
  have ht' : s+r ∈ Icc 0 T := ⟨hs.1.trans htr.1.le,htr.2⟩
  have hm (y) : u (s+r) y ≤ u (s+r) w :=
    (mul_le_mul_iff_right₀ (exp_pos (-(d*r)))).mp
      ((hu' r (right_mem_Icc.mpr hr.1.le) y).trans_eq hw.symm)
  have hz := hw
  rw [Real.exp_neg,← div_eq_inv_mul,div_eq_iff (exp_pos _).ne',mul_comm M] at hz
  have hl : M ≤ u (s+r) w := by
    rw [hz]
    exact le_mul_of_one_le_left hM.le (Real.one_le_exp_iff.mpr (mul_nonneg hd hr.1.le))
  have hq := h _ htr w hm hl (hz.trans_le (hx _ (hr.2.trans (sub_le_self _ hs.1))))
  have htr' : MapsTo (fun p => s+p) (Icc 0 r) (Icc 0 T) :=
    fun _ hp => ⟨add_nonneg hs.1 hp.1,(add_le_add le_rfl hp.2).trans htr.2⟩
  have hd' := (time_within hu hb hγ ht' w).comp r
    (((hasDerivAt_id' r).const_add s).hasDerivWithinAt (s := Icc 0 r)) htr'
  rw [mul_one] at hd'
  have hJ : HasDerivWithinAt (fun p => d*p) d (Icc 0 r) r := by
    simpa using (((hasDerivAt_id' r).const_mul d).hasDerivWithinAt (s := Icc 0 r))
  have hh := Decay.derivative_at_minimum hr.1 le_rfl (Critical.derivative hJ hd').neg
    (fun p hp => neg_le_neg ((hu' p hp w).trans_eq hw.symm))
  have hn := mul_neg_of_pos_of_neg (exp_pos (-(d*r)))
    (show -d*u (s+r) w + softQ b γ (u (s+r)) w < 0 by linarith only [hq])
  simp only [Function.comp_apply] at hh
  linarith only [hh,hn]

end SliceBound
end FengWangKac.Boltzmann.Continuation.Viscosity
