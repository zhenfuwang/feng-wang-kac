import FengWangKac.BoltzmannHSLpPersistence

/-! # A distributional lower bound on the essential maxima of a singular limit -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann
namespace Continuation.Viscosity
open JointEntropyPair Sharp Sharp.Rosenthal Sums InformationTheory LongTime Appendix
open Decay

variable {c C a A L B K M R T r s d δ ε τ γ l D ν₀ Λ α η ρ γ₀ γ₁ U P I : ℝ}
variable {f g : Velocity → ℝ} {v w : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {N n k j : ℕ} {p : Pair} {σ : Direction}
variable {X Y x y z t : ℝ} {e e' : Direction} {b₁ b₂ b' : Angular}
variable {ν₁ ν₂ D₁ D₂ l₁ l₂ : ℝ} {β₁ β₂ : ℝ → ℝ}
variable {seq : ℕ → Velocity → ℝ} {flows : ℕ → ℝ → Velocity → ℝ}
variable {q : ℝ → Velocity → ℝ} {γ' : ℝ}
variable {φ : ℕ → ℕ} {ψ : Velocity → ℝ}



/-- Times at which the velocity profile exceeds a given height on a set
of positive measure. -/
def highTimes (u : ℝ → Velocity → ℝ) (T M : ℝ) :=
  {t ∈ Icc 0 T | ¬∀ᵐ v ∂volume, u t v ≤ M}

theorem high_hit (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hγ : VerySoft γ) (hα : 0 < α) (hT : 0 < T) (hM : 0 < M)
    (hh : ¬∃ q c K r B, q 0 = f ∧ LogSolution b γ q T c K r (L+1) B) :
    ∃ τ ∈ Ioc 0 T, ∃ q c K r B, q 0 = f ∧ LogSolution b γ q τ c K r (L+1) B ∧
      ∃ v, (q τ v)^(-α) < M^(-α)/2 := by
  obtain ⟨R,hR,hC,h₀⟩ := ((eventually_gt_atTop (0:ℝ)).and ((eventually_gt_atTop C).and
    ((tendsto_rpow_neg_atTop hα).eventually
      (gt_mem_nhds (half_pos (Real.rpow_pos_of_pos hM (-α))))))).exists
  obtain ⟨τ,hτ,q,c,K,r,B,hi,hq,hs⟩ := datum_stopped hf hb hγ (hC.trans (lt_add_one R)) hT
  have ht : τ < T := hτ.2.lt_of_ne (fun he => hh ⟨q,c,K,r,B,hi,he ▸ hq⟩)
  obtain ⟨v,hv⟩ := hs ht 1 one_pos
  exact ⟨τ,hτ,q,c,K,r,B,hi,hq,v,
    (Real.rpow_le_rpow_of_nonpos hR ((add_le_add_iff_right _).mp hv)
      (neg_nonpos.mpr hα.le)).trans_lt h₀⟩

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem high_interval (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hα : 0 < α) (he : γ+α = -2) :
    ∃ P > (0:ℝ), ∀ T > (0:ℝ), (¬∃ M, Ceiling u T M) →
      ∀ M ≥ C, ∃ τ ∈ Ioc (window α P M) T,
        Icc (τ-window α P M) τ ⊆ highTimes u T M := by
  obtain ⟨P,hP,hp⟩ := max_slope hb S.soft hα he (Fisher.cubicCap f)
  refine ⟨P,hP,?_⟩
  intro T hT hh M hM
  obtain ⟨τ,hτ,q,c,K,r,B,hi,hq,v,hv⟩ := high_hit hf hb S.soft hα hT
    (hf.amplitude.trans_le hM) (mt (h.bounded_iff hf hb hT).mpr hh)
  have hc (s) (hs : s ∈ Icc 0 τ) :
      Expected volume (fun w => q s w^3) (Fisher.cubicCap f) := by
    have ha := Fisher.regular_cubic hq hb S.soft hg hd hs
    rwa [hi] at ha
  have hz (w : Velocity) : q 0 w ≤ M := by
    rw [hi]
    exact (hf.slice.bounds.upper_const _).trans hM
  obtain ⟨ht,hj⟩ := persistence hq hb.folded S.soft hα hP
    (fun s hs => hp (hq.slice s hs) (hc s hs)) hv hz
  refine ⟨τ,⟨ht,hτ.2⟩,?_⟩
  intro s hs
  have hs' : s ∈ Icc 0 τ := Icc_subset_Icc (sub_nonneg.mpr ht.le) le_rfl hs
  have hs'' := Icc_subset_Icc_right hτ.2 hs'
  obtain ⟨w,hw⟩ := hj s hs
  exact ⟨hs'',fun hc => hw.not_ge (h.transfer hq hi hs' hc w)⟩

theorem high_tail (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hα : 0 < α) (he : γ+α = -2) :
    ∃ P > (0:ℝ), ∀ T > (0:ℝ), (¬∃ M, Ceiling u T M) →
      ∀ M ≥ C, ENNReal.ofReal (window α P M) ≤ volume (highTimes u T M) := by
  obtain ⟨P,hP,hp⟩ := h.high_interval hf hb hg hd hα he
  refine ⟨P,hP,?_⟩
  intro T hT hh M hM
  obtain ⟨τ,_,hi⟩ := hp T hT hh M hM
  have hl := measure_mono (μ := volume) hi
  rwa [Real.volume_Icc,sub_sub_cancel] at hl

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
