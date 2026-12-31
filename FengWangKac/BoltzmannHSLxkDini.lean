import FengWangKac.BoltzmannHSLxjDirectional

/-! # One-sided comparison without time continuity of an optimization problem -/

noncomputable section
open Real Set Filter
open scoped InnerProductSpace Topology

namespace FengWangKac.Boltzmann
namespace Transport
open MeasureTheory
open scoped ENNReal

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {H : Type} {Ω : Type} [MeasurableSpace Ω]
variable {K L M T R C D ε η δ r s t u : ℝ} {y z v w : E}

/-- A continuous left minorant and local growth on the right suffice for
the scalar comparison. -/
theorem compare_right (f : ℝ → ℝ) (hT : 0 ≤ T)
    (hl : ∀ t ∈ Icc 0 T, ∃ g : ℝ → ℝ, ContinuousWithinAt g (Icc 0 T) t ∧
      g t = f t ∧ ∀ s ∈ Icc 0 t, g s ≤ f s)
    (hr : ∀ t ∈ Ico 0 T, ∀ᶠ s in 𝓝[>] t, f s ≤ f t + (s-t)*K) :
    f T ≤ f 0 + T*K := by
  let S := {s | s ∈ Icc 0 T ∧ f s ≤ f 0 + s*K}
  have hz : 0 ∈ S := ⟨⟨le_rfl,hT⟩,by simp⟩
  have hn : S.Nonempty := ⟨0,hz⟩
  have hb : BddAbove S := ⟨T,fun _ h => h.1.2⟩
  let t := sSup S
  have ht : t ∈ Icc 0 T := ⟨le_csSup hb hz,csSup_le hn fun _ h => h.1.2⟩
  have ht' : t ∈ S := by
    refine ⟨ht,?_⟩
    obtain ⟨g,hc,he,hm⟩ := hl t ht
    haveI : (𝓝[S] t).NeBot := mem_closure_iff_nhdsWithin_neBot.mp (csSup_mem_closure hn hb)
    rw [← he]
    refine le_of_tendsto_of_tendsto (hc.mono (show S ⊆ Icc 0 T from fun _ h => h.1))
      (f := g) (g := fun s => f 0 + s*K)
      (tendsto_const_nhds.add (tendsto_id.mono_left nhdsWithin_le_nhds |>.mul tendsto_const_nhds)) ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (hm s ⟨hs.1.1,le_csSup hb hs⟩).trans hs.2
  rcases ht.2.eq_or_lt with he | h
  · exact he ▸ ht'.2
  obtain ⟨s,hs,hg⟩ := ((hr t ⟨ht.1,h⟩).and (Ioo_mem_nhdsGT h)).exists
  have hs' : s ∈ S := ⟨⟨ht.1.trans hg.1.le,hg.2.le⟩,by linarith [ht'.2]⟩
  exact (not_lt.mpr (le_csSup hb hs') hg.1).elim

theorem drift_growth {f g : ℝ → ℝ} (hs : 0 ≤ s) (ht : s < T)
    (hd : HasDerivWithinAt f (g s) (Ici 0) s) (hc : ContinuousWithinAt g (Ici 0) s)
    (hε : 0 < ε) :
    ∀ᶠ t in 𝓝[>] s, t ∈ Icc s T ∧ f t ≤ f s + (t-s)*(g t+ε) := by
  have hd' := (hd.mono (show Ici s ⊆ Ici 0 from Ici_subset_Ici.mpr hs)).Ioi_of_Ici
  have hh := hd'.limsup_slope_le' (by simp) (show g s < g s + ε/2 by linarith)
  have hg : Tendsto g (𝓝[>] s) (𝓝 (g s)) :=
    hc.mono (fun _ h => hs.trans h.le)
  filter_upwards [hh,Ioo_mem_nhdsGT ht,hg.eventually
    (lt_mem_nhds (by linarith : g s - ε/2 < g s))] with t hx hy hz
  refine ⟨⟨hy.1.le,hy.2.le⟩,?_⟩
  rw [slope_def_field] at hx
  have hu : f t - f s ≤ (g t+ε)*(t-s) :=
    (div_le_iff₀ (sub_pos.mpr hy.1)).mp (by linarith)
  linarith

end Transport
end FengWangKac.Boltzmann
