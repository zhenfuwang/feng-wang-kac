import FengWangKac.KacProcessInitial

/-! # The continuous martingale problem for the prescribed weak solution -/

noncomputable section
open MeasureTheory Filter Real Set
open scoped ContDiff Topology ENNReal

namespace FengWangKac.KacProcess
open ParticleFisher

variable {N : ℕ} {a : InitialBounds} {W R : RadialWeight N}
variable {f g φ : Configuration N → ℝ} {F G : ℝ → Configuration N → ℝ}
variable {μ ν : Measure (Configuration N)} {t s r c B : ℝ} {A D : Set (Configuration N)}
variable {Ω : Type*} [MeasurableSpace Ω] {Q : Measure Ω} {X Y : ℝ → Ω → Configuration N}
variable {hn : 0 < N} {H : Ω → ℝ} {U : Set Ω}
open KacDiffusion Finset Metric Sharp.Difference
variable {z : Velocity} {V : Configuration N} {δ C K D : ℝ}
  {i j : Fin N} {k : Fin 3} {S : Set (Configuration N)}

variable {p : Velocity → ℝ}

structure Dynamics (hp : PositiveDensity p) (F : ℝ → Configuration N → ℝ)
    (Q : Measure Ω) (X : ℝ → Ω → Configuration N) : Prop where
  probability : IsProbabilityMeasure Q
  independent : Q.map (X 0) = Measure.pi (fun _ : Fin N => (hp.law : Measure Velocity))
  laws : ∀ t, 0 ≤ t → Q.map (X t) = law (F t)
  paths : Conservative Q X
  markov : ∃ (W : RadialWeight N) (hn : 0 < N),
    Realization (propagator W hn) (law (tensorDensity p)) Q X

theorem dynamics_for_solution (hn : 0 < N) (hp : InitialDensity a p)
    (hF : IsWeakKacSolution F) (hi : F 0 =ᵐ[volume] tensorDensity p) :
    ∃ (Q : Measure (Answers (Configuration N))) (X : ℝ → Answers (Configuration N) → Configuration N),
      Dynamics (show PositiveDensity p from ⟨hp.pos,hp.mass⟩) F Q X := by
  have hd : PositiveDensity p := ⟨hp.pos,hp.mass⟩
  obtain ⟨W,hw⟩ := product_packet hp N
  obtain ⟨Q,X,hQ,h,hc⟩ := continuous_process hn hw.law_le
  refine ⟨Q,X,⟨?_⟩,h.start.trans (hd.tensor_law N),fun t ht => ?_,hc,W,hn,h⟩
  · rw [hQ,hd.tensor_law,measure_univ]
  exact (h.marginal ht).trans (product_marginal hn hp hw hF hi ht)

theorem Dynamics.martingale {hp : PositiveDensity p} (h : Dynamics hp F Q X)
    (hs : 0 ≤ s) (hst : s ≤ t) (hH : Measurable[past X s] H) (hb : ∀ x, |H x| ≤ B)
    (hc : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) :
    Balance Q s t (fun x => φ (X s x) * H x) (fun x => φ (X t x) * H x)
      (fun r x => generator φ (X r x) * H x) := by
  obtain ⟨_,_,hr⟩ := h.markov
  exact hr.diffusion hs hst hH hb hc hk

end FengWangKac.KacProcess
