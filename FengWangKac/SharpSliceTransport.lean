import FengWangKac.SharpSmoothTransportOrder
import FengWangKac.SuperadditivityMarginals

/-! # L¹ stability of particle trajectories and their first marginals -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ContDiff Topology
namespace FengWangKac.Sharp

variable {n k : ℕ} {t T K B : ℝ} {F G X Y : Configuration n → ℝ}

theorem RadialInput.abs_difference (h : RadialInput F) (k : RadialInput G) :
    RadialInput (fun V => |F V - G V|) := by
  obtain ⟨W,hw⟩ := (h.add k).upper
  refine ⟨(h.integrable.sub k.integrable).abs,ae_of_all _ fun _ => abs_nonneg _,W,?_⟩
  filter_upwards [hw,h.nonneg,k.nonneg] with V hv hf hg
  exact (abs_sub _ _).trans (by rwa [abs_of_nonneg hf,abs_of_nonneg hg])

theorem WeakTransport.l1 (h : WeakTransport t F X) (k : WeakTransport t G Y)
    (hn : 0 < n) (ht : 0 ≤ t) :
    (∫ V, |X V - Y V|) ≤ ∫ V, |F V - G V| := by
  obtain ⟨Z,hZ⟩ := (h.input.abs_difference k.input).transport t
  have hx := h.mono (hZ.add k) hn ht (ae_of_all _ fun V =>
    sub_le_iff_le_add.mp (le_abs_self (F V - G V)))
  have hy := k.mono (hZ.add h) hn ht (ae_of_all _ fun V =>
    sub_le_iff_le_add.mp (by rw [abs_sub_comm]; exact le_abs_self (G V - F V)))
  refine (integral_mono_ae ((h.integrable ht).sub (k.integrable ht)).abs
    (hZ.integrable ht) ?_).trans_eq (hZ.mass ht)
  filter_upwards [hx,hy] with V h₁ h₂
  exact abs_sub_le_iff.mpr ⟨sub_le_iff_le_add.mpr h₁,sub_le_iff_le_add.mpr h₂⟩

theorem marginal_l1 (h : Integrable F) (g : Integrable G) (hk : k ≤ n) :
    (∫ x, |marginalDensity hk F x - marginalDensity hk G x|) ≤ ∫ V, |F V - G V| := by
  let e : Fin k ⊕ Fin (n-k) ≃ Fin n := finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hk))
  have hp := measurePreserving_joinBlocks e
  have hi := (hp.integrable_comp_emb (joinBlocks e).measurableEmbedding).mpr h
  have hj := (hp.integrable_comp_emb (joinBlocks e).measurableEmbedding).mpr g
  have hw := (hi.sub hj).abs
  refine (integral_mono_ae (hi.integral_prod_left.sub hj.integral_prod_left).abs
    hw.integral_prod_left ?_).trans_eq ?_
  · filter_upwards [hi.prod_right_ae,hj.prod_right_ae] with x hx hy
    simp only [Pi.sub_apply]
    rw [← integral_sub hx hy]
    exact abs_integral_le_integral_abs
  exact (integral_prod _ hw).symm.trans (hp.integral_comp' (fun V => |F V - G V|))

end FengWangKac.Sharp
