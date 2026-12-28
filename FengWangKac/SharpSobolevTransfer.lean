import FengWangKac.SharpTraceTransfer

/-! # The transfer lemma for weak initial logarithmic derivatives -/

noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped Topology InnerProductSpace ContDiff

namespace FengWangKac.Sharp

variable {L J K T B t : ℝ} {n : ℕ} {f g : Velocity → ℝ}
variable {u b : ℝ → Velocity → ℝ}
variable {l U G H h p : ℝ} {v x y : Velocity} {a : InitialBounds}

theorem transfer_of_sobolev (hL : 0 < L) (hJ : 0 < J) (hK : 0 < K) (hT : 0 ≤ T) :
    ∃ A > (0:ℝ), ∃ B > (0:ℝ), ∃ C > (0:ℝ),
      ∀ u, SobolevData L J K (u 0) → SobolevFlow (u 0) u →
      ∀ {n : ℕ} (hn : 1 ≤ n) {h : ℝ}, 0 < h → h ≤ 1 → (n:ℝ)*h^2 ≤ 1 →
      ∀ {F P : ℝ → Configuration n → ℝ}, IsWeakKacSolution F → IsWeakKacSolution P →
        F 0 =ᵐ[volume] tensorDensity (u 0) →
        P 0 =ᵐ[volume] tensorDensity (smooth h (u 0)) →
        ∀ t ∈ Icc 0 T, TransferEstimate hn (F t) (P t) (u t) h A B C := by
  obtain ⟨l,_,U,_,G,_,H,_,hr⟩ := power_data_of_control (SobolevData.bounds hL hJ hK)
  obtain ⟨p,hp,M,hM,hp'⟩ := powers_of_sobolev hL hJ hK hT
  obtain ⟨A,hA,B,hB,C,hC,h⟩ := trace_transfer l U G H hp.1 hp.2.le hM
  refine ⟨A,hA,B,hB,C,hC,?_⟩
  intro u hi hu
  have hv := hu.complete
  have hc : Continuous (u 0) :=
    hv.joint.comp_continuous (continuous_const.prodMk continuous_id) fun _ =>
      ⟨le_refl (0:ℝ),mem_univ _⟩
  have ht (v) : ContinuousOn (fun t => u t v) (Ici 0) :=
    hv.joint.comp (continuous_id.prodMk continuous_const).continuousOn fun _ hz =>
      ⟨hz,mem_univ _⟩
  have d := hr u (hi.control hc hL hJ hK) hv.trajectory hv.smooth hv.norms
  intro n hn ε hε hε' hb F P hF hP
  exact h u d ht (hp' u hi hu).1 hn hε hε' hb hF hP

end FengWangKac.Sharp
