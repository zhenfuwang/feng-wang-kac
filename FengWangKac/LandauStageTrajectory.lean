import FengWangKac.LandauStageSlice

/-! # Restriction of the extracted path to any interior horizon -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac
namespace Landau
open Bernstein Higher HigherBernstein

variable {t T s τ r K M C c B L R A d m α β δ ε η a₀ b₀ y₀ X Y U V S : ℝ}
variable {v w x y z p q ξ ζ : Velocity} {f g h ψ : Velocity → ℝ}
variable {u b l : ℝ → Velocity → ℝ} {σ : ℝ → Velocity → DiffusionFrame}
variable {σ₀ : DiffusionFrame} {a : InitialBounds} {i j k : Fin 3}
variable {I J : Word} {n N k₀ m₀ j₀ i₀ : ℕ} {P Q : ℝ → ℝ}
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
namespace Stage
open Cut
variable {Z : Extraction a B T f}

theorem restrict (Z : Extraction a B T f) (hs : 0 < S) (he : S < Z.τ) :
    Nonempty (Run Z S) := by
  obtain ⟨P,hp,hi,hm⟩ := clock hs he
  have h₀ (t : ℝ) (ht : 0 ≤ t) : P t ∈ Ico 0 Z.τ := by
    rcases ht.eq_or_lt with rfl | hh
    · rw [(hi 0 hs.le).eq_of_nhds]
      exact ⟨le_rfl,Z.positive⟩
    exact Ioo_subset_Ico_self (hm hh)
  choose σ hσ _ using fun (t : ℝ) (x : Velocity) =>
    (Z.bounded (P t)).frame (Z.slice _) (fun y => (Z.range _ y).1) x
  refine ⟨⟨fun t => Z.u (P t),σ,⟨hs,fun t ht => Z.pos (Ico_subset_Icc_self (h₀ t ht)),
    (Z.continuous.comp ((hp.continuous.comp continuous_fst).prodMk continuous_snd)).continuousOn,
    Z.smooth.comp (((hp.comp contDiff_fst).prodMk contDiff_snd).contDiffOn)
      (fun _ hz => ⟨hm hz.1,hz.2⟩),fun _ _ => Z.coeff _,fun t _ => hσ t,?_⟩,
    he,fun t ht => congrArg Z.u (hi t ht).eq_of_nhds,
    fun t ht => ⟨_,h₀ t ht,rfl⟩,fun t ht => ⟨_,hm ht,rfl⟩⟩⟩
  intro t ht hts x
  have hu : (fun r => Z.u (P r) x) =ᶠ[𝓝 t] (fun r => Z.u r x) :=
    (hi t hts).mono fun r hr => congrArg (fun s => Z.u s x) hr
  have hd := (Z.equation (show t ∈ Ioo 0 Z.τ from ⟨ht,hts.trans_lt he⟩) x).congr_of_eventuallyEq hu
  have hf := hσ t x
  rw [(hi t hts).eq_of_nhds] at hf ⊢
  rw [hd.deriv,operator,(Z.coeff t x).contraction_eq
    (c2 (Z.regular ⟨ht,hts.trans he.le⟩)) hf]
  rfl

namespace Run
variable (W : Run Z S)

theorem initial : W.u 0 = f := (W.agree 0 W.flow.horizon.le).trans Z.initial

theorem density : InitialDensity a (W.u 0) := W.initial.symm ▸ Z.family.density

theorem ceiling (t : ℝ) (ht : 0 ≤ t) (x : Velocity) : W.u t x ≤ B := by
  obtain ⟨s,_,hs⟩ := W.values t ht
  rw [hs]
  exact (Z.range s x).2

end Run

end Stage

end Landau

end FengWangKac
