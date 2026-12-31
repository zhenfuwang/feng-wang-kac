import FengWangKac.BoltzmannHSLpIdentification

/-! # An essential boundedness criterion on one global weak trajectory -/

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



def Ceiling (u : ℝ → Velocity → ℝ) (T M : ℝ) : Prop :=
  ∀ᵐ t ∂volume.restrict (Icc 0 T), ∀ᵐ v ∂volume, u t v ≤ M

theorem Ceiling.restrict (h : Ceiling u T M) (ht : t ≤ T) : Ceiling u t M :=
  ae_mono (Measure.restrict_mono (Icc_subset_Icc_right ht) le_rfl) h

namespace Scheme.Limit

variable {S : Scheme b γ f} (h : S.Limit φ u)
include h

theorem ceiling (hq : LogSolution b γ q T c C a A L)
    (hi : q 0 = f) (hT : 0 < T) (hu : Ceiling u T M) :
    ∀ t ∈ Icc 0 T, ∀ v, q t v ≤ M := by
  intro t ht v
  have he : (fun s => max (q s v) M) =ᵐ[volume.restrict (Icc 0 T)] (fun _ => M) := by
    filter_upwards [hu,ae_restrict_mem measurableSet_Icc] with s hs hs'
    exact max_eq_right (h.transfer hq hi hs' hs v)
  exact max_eq_right_iff.mp (Measure.eqOn_Icc_of_ae_eq volume hT.ne he
    ((hq.continuous_time v).sup continuousOn_const) continuousOn_const ht)

theorem bounded (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hT : 0 < T) (hu : Ceiling u T M) :
    ∃ q c K r B, q 0 = f ∧ LogSolution b γ q T c K r (L+1) B ∧
      Classical b γ q T ∧ VerySoftRates b γ q T K r (L+1) ∧
      ∀ t ∈ Icc 0 T, (∀ v, q t v ≤ M) ∧ u t =ᵐ[volume] q t := by
  have hC := (le_max_left C M).trans_lt (lt_add_one (max C M))
  have hM := (le_max_right C M).trans_lt (lt_add_one (max C M))
  obtain ⟨τ,hτ,q,c,K,r,B,hi,hq,he⟩ := datum_stopped hf hb S.soft hC hT
  have ht : τ = T := hτ.2.eq_or_lt.resolve_right fun hx =>
    no_contact hM (h.ceiling hq hi hτ.1 (hu.restrict hτ.2) τ (right_mem_Icc.mpr hτ.1.le)) (he hx)
  subst τ
  exact ⟨q,c,K,r,B,hi,hq,ClassicalUpgrade.Third.classical hq S.soft hb hT,
    hq.all_rates S.soft hb,fun t ht => ⟨h.ceiling hq hi hT hu t ht,h.agreement hq hi ht⟩⟩

theorem bounded_iff (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hT : 0 < T) :
    (∃ M, Ceiling u T M) ↔
      ∃ q c K r B, q 0 = f ∧ LogSolution b γ q T c K r (L+1) B := by
  constructor
  · rintro ⟨M,hu⟩
    obtain ⟨q,c,K,r,B,hi,hq,_⟩ := h.bounded hf hb hT hu
    exact ⟨q,c,K,r,B,hi,hq⟩
  rintro ⟨q,c,K,r,B,hi,hq⟩
  refine ⟨K,?_⟩
  unfold Ceiling
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  filter_upwards [h.agreement hq hi ht] with v hv
  exact hv.trans_le ((hq.slice t ht).bounds.upper_const v)

theorem global_of_ceilings (hf : Datum f C a L) (hb : PowerAngles b β ν₀ (π/2) l D)
    (hg : Fisher.SphereGap (unfolded b) Λ) (hd : γ^2 ≤ 4*Λ)
    (hu : ∀ T > 0, ∃ M, Ceiling u T M) :
    ∃ q, GlobalClassical b γ q ∧ Conclusions b γ f C a L q (particles hf.slice hb.folded S.soft) ∧
      ∀ t ≥ 0, u t =ᵐ[volume] q t := by
  obtain ⟨q,hq,hq'⟩ := glue hb.folded S.soft (fun T hT => (h.bounded_iff hf hb hT).mp (hu T hT))
  refine ⟨q,ClassicalUpgrade.Third.global_classical hq'.regular S.soft hb,
    reference hq' hq hf hb S.soft hg hd,?_⟩
  intro t ht
  obtain ⟨_,_,_,_,ht'⟩ := hq' t ht
  exact h.agreement ht' hq (right_mem_Icc.mpr ht)

end Scheme.Limit

end Continuation.Viscosity
end FengWangKac.Boltzmann
