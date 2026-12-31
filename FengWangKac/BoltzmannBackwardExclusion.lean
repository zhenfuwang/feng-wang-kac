import FengWangKac.BoltzmannBackwardSlope
import FengWangKac.BoltzmannBackwardContact

/-! # Excluding regular terminal profiles at a finite lifetime -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.Backward
open JointEntropyPair Sharp Sums InformationTheory LongTime

variable {n : ℕ} {i j k : Fin n} {W : Rate} {b : Angular} {β : ℝ → ℝ}
variable {γ ν₀ θ l D c C a A L B K M R T α m r s t d δ ε τ Λ : ℝ}
variable {f g ψ : Velocity → ℝ} {u q : ℝ → Velocity → ℝ} {v w : Velocity}
variable {S : Set (Configuration n)} {x : State n} {V : Configuration n}
variable {p : Pair} {σ : Direction} {F G : Configuration n → ℝ}
variable {μ : Measure Velocity} {m' d' L' K' c' C' A' a' : ℝ}
variable {X Y : ℝ → State n} {Z : ∀ n, ℝ → State n}
variable {seq : ℕ → Velocity → ℝ} {ι : Type*} {φ : ℕ → ℕ} {h : Velocity → ℝ}
open Viscosity Partial Partial.Smoothing
variable {P : Scheme b γ f} {times : ℕ → ℝ}
open Appendix Relaxation
variable {ξ y z : Velocity} {η κ ρ ν δ₀ U h₀ τ₀ : ℝ} {γ₀ γ₁ : ℝ}
variable {p₀ p₁ p₂ j₀ k₀ z₀ z₁ σ₀ h₁ s₀ N : ℝ}

theorem high (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (he : FiniteLife b γ f T) (hs : s ∈ Ioo 0 T) (hM : 0 < M) :
    ∃ τ ∈ Ioo s T, ∃ v, 4*M ≤ branch b γ f τ v := by
  obtain ⟨τ,hτ,v,hv⟩ := he.hit hf hb hγ hs one_pos (by positivity : 0 < (4*M)⁻¹)
  obtain ⟨_,_,_,_,_,_,hq⟩ := he.before hb.folded hγ ⟨hs.1.trans hτ.1,hτ.2⟩
  have hp := (hq.slice _ (right_mem_Icc.mpr hq.time)).density.pos v
  rw [rpow_neg_one] at hv
  exact ⟨τ,hτ,v,((inv_lt_inv₀ hp (by positivity)).mp hv).le⟩

/-- The trace at the first obstruction cannot have this spatial growth
exponent when the essential peak has a finite time integral of order p₀. -/
theorem exclusion (hf : Datum f C a L) (hP : P.Limit φ u)
    (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hΛ : γ^2 ≤ 4*Λ)
    (hd : -2-γ < δ) (hu : δ ≤ 1) (ha : ν₀ < δ) (hk : 0 < κ)
    (he : γ + κ = -ν₀) (hp : 0 < p₀) (hi : PowerBudget u p₀ T)
    (hm : κ < m) (hc : κ * δ < (3-κ) * p₀ * m) (hl : FiniteLife b γ f T) :
    ¬ Growth (u T) m := by
  intro ht
  have hk' : κ < 3 := by linarith [hb.exponent.1,P.soft.1]
  obtain ⟨j,z,z',H⟩ := choose_scales hk hk' (hb.exponent.1.trans ha) hm hp hc
  obtain ⟨N,U,hU,hd'⟩ := slope hP hb hg hΛ hd hu ha he ht H
  have hs : Tendsto (fun M : ℝ => 4*U*M^(-p₀)) atTop (𝓝 0) := by
    simpa using (tendsto_rpow_neg_atTop hp).const_mul (4*U)
  obtain ⟨M,hM,hN,hsmall,s,hs',hshort,hq⟩ := ((eventually_ge_atTop (1:ℝ)).and
    ((eventually_ge_atTop N).and ((hs.eventually (gt_mem_nhds one_pos)).and
      (earlier hl.1 hp hi)))).exists
  have hM' := zero_lt_one.trans_le hM
  obtain ⟨τ,hτ,v,hv⟩ := high hf hb P.soft hl hs' hM'
  obtain ⟨h0,c,C',a',A',L',hu'⟩ := hl.before hb.folded P.soft ⟨hs'.1.trans hτ.1,hτ.2⟩
  have hτ' : s ∈ Icc 0 τ := ⟨hs'.1.le,hτ.1.le⟩
  have hx := (mul_le_mul_of_nonneg_left ((sub_le_sub_right hτ.2.le s).trans hshort)
    (by positivity : 0 ≤ 4*U)).trans hsmall.le
  obtain ⟨t,ht',w,hw,hlo,hhi,hg'⟩ := contact hu' hb.folded P.soft hτ' hU hM' hx
    (hP.transfer hu' h0 hτ' hq) hv
  exact hg'.not_ge (hd' hτ.2.le h0 hu' M hM hN t ⟨(hs'.1.trans ht'.1).le,ht'.2⟩
    ((sub_le_sub_left ht'.1.le T).trans hshort) w hw hlo hhi)

end Continuation.Backward
end FengWangKac.Boltzmann
