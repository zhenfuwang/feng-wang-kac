import FengWangKac.BoltzmannPairLimitThermal

/-! # Matching the entropy drop to every thermal reference -/

noncomputable section
open MeasureTheory Real Set Filter
open scoped ENNReal InnerProductSpace Topology ContDiff
namespace FengWangKac.Boltzmann
namespace Continuation.PairLimit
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
open Terminal Appendix
variable {W' : Rate} {z : Event} {H H' : Event → ℝ} {J J' : Pair → ℝ}

theorem stationary_upper_from (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ t) (hₛ : CompactChaos.Point (particles hf.slice hb hγ) (version P φ) s)
    (hp : ∀ᵐ r ∂volume.restrict (Ioc s t), PairConvergence (particles hf.slice hb hγ) (version P φ) r)
    (hτ : 0 < τ) (hε : 0 < ε) :
    let g := thermal τ 0
    let Z := particles hf.slice hb hγ
    ∀ᶠ n in atTop, stationaryAt Z g n t < velocityEntropy (version P φ t) g + ε := by
  intro g Z
  let w := version P φ
  let e := stationaryAt Z g
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ 0
  have hv := version_limit hP
  have he : ∀ x y, s ≤ x → x ≤ y → y ≤ t → LowerOn b γ w e x y :=
    fun _ _ hs hst hy _ _ hH _ hδ R _ hε =>
      integrated_on hf.slice hg hb hγ (ae_restrict_of_ae_restrict_of_subset
        (Ioc_subset_Ioc hs hy) hp) (hs₀.trans hs) hst hH hδ R hε
  have hl := gluing_from (e := e) hv he hs₀ hs₁ (half_pos hε)
  have hh := CompactChaos.frozen hP hf hb hγ hs₀ hₛ hg.density hg.bounds
  have h₀ : Tendsto (fun n => e n s) atTop (𝓝 (velocityEntropy (w s) g)) := hh
  have hm : velocityEntropy (w s) g - velocityEntropy (w t) g =
      boltzmannEntropy (w s) - boltzmannEntropy (w t) := by
    have h₁ := thermal_change hv hf.slice hs₀ hτ
    have h₂ := thermal_change hv hf.slice (hs₀.trans hs₁) hτ
    unfold w g
    linarith only [h₁,h₂]
  filter_upwards [hl,h₀.eventually (gt_mem_nhds
    (lt_add_of_pos_right _ (half_pos hε)))] with n hn hn'
  change e n t < velocityEntropy (w t) g + ε
  change boltzmannEntropy (w s) - boltzmannEntropy (w t) - ε/2 ≤ e n s - e n t at hn
  linarith only [hn,hn',hm]

theorem stationary_upper_on (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : ∀ᵐ r ∂volume.restrict (Ioc 0 t), PairConvergence (particles hf.slice hb hγ) (version P φ) r)
    (hτ : 0 < τ) (ht : 0 ≤ t) (hε : 0 < ε) :
    let g := thermal τ 0
    let Z := particles hf.slice hb hγ
    ∀ᶠ n in atTop, stationaryAt Z g n t < velocityEntropy (version P φ t) g + ε :=
  stationary_upper_from hP hf hb hγ le_rfl ht
    (initial_point (version_limit hP) hf.slice hb hγ) hp hτ hε

theorem stationary_upper (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : PairLimitAE (particles hf.slice hb hγ) (version P φ))
    (hτ : 0 < τ) (ht : 0 ≤ t) (hε : 0 < ε) :
    let g := thermal τ 0
    let Z := particles hf.slice hb hγ
    ∀ᶠ n in atTop, stationaryAt Z g n t < velocityEntropy (version P φ t) g + ε :=
  stationary_upper_on hP hf hb hγ (ae_restrict_of_ae_restrict_of_subset
    Ioc_subset_Ioi_self hp) hτ ht hε

theorem at_time_from (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hs₀ : 0 ≤ s) (hs₁ : s ≤ t) (hₛ : CompactChaos.Point (particles hf.slice hb hγ) (version P φ) s)
    (hp : ∀ᵐ r ∂volume.restrict (Ioc s t), PairConvergence (particles hf.slice hb hγ) (version P φ) r)
    (h : PairConvergence (particles hf.slice hb hγ) (version P φ) t) :
    CompactChaos.Point (particles hf.slice hb hγ) (version P φ) t := by
  have ht := hs₀.trans hs₁
  refine tendsto_order.mpr ⟨fun y hy => ?_,fun y hy => ?_⟩
  · filter_upwards [eventually_ge_atTop 2] with n hn
    exact hy.trans_le (CompactChaos.finite hP hf hb hγ hn ht).entropy_nonneg
  obtain ⟨c,hc,A,hA,hl⟩ := version_floor P φ ht
  have hfl : Floor (version P φ t) c A := ⟨hc,hA,hl t (right_mem_Icc.mpr ht)⟩
  obtain ⟨τ,hτ,d,hb'⟩ := cold hfl
  have hv := version_limit hP
  have hw := version_density hP ht
  obtain ⟨_,_,_,_,hg⟩ := thermal_stationary hτ 0
  obtain ⟨ψ,M,hψ,hb'',hq⟩ := approximate_log hw (hv.density _ ht).measurable hg.measurable hb'
    (hv.relative ht hτ 0).1 (half_pos hy)
  filter_upwards [eventually_ge_atTop 2,
    stationary_upper_from hP hf hb hγ hs₀ hs₁ hₛ hp hτ (half_pos hy),
    (h.sample hw hψ).eventually (lt_mem_nhds hq)] with n hn hn' hn''
  have hh := tested_entropy hw hg.density (CompactChaos.finite hP hf hb hγ hn ht)
    (hg.finite hf.slice hb hγ hn ht) hψ hb''
  refine hh.trans_lt ?_
  unfold stationaryAt at hn'
  linarith only [hn',hn'']

theorem at_time_on (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : ∀ᵐ r ∂volume.restrict (Ioc 0 t), PairConvergence (particles hf.slice hb hγ) (version P φ) r)
    (ht : 0 ≤ t) (h : PairConvergence (particles hf.slice hb hγ) (version P φ) t) :
    CompactChaos.Point (particles hf.slice hb hγ) (version P φ) t :=
  at_time_from hP hf hb hγ le_rfl ht
    (initial_point (version_limit hP) hf.slice hb hγ) hp h

theorem at_time (hP : P.Limit φ u) (hf : Datum f C a L)
    (hb : b.Folded) (hγ : VerySoft γ)
    (hp : PairLimitAE (particles hf.slice hb hγ) (version P φ))
    (ht : 0 ≤ t) (h : PairConvergence (particles hf.slice hb hγ) (version P φ) t) :
    CompactChaos.Point (particles hf.slice hb hγ) (version P φ) t :=
  at_time_on hP hf hb hγ (ae_restrict_of_ae_restrict_of_subset
    Ioc_subset_Ioi_self hp) ht h

end Continuation.PairLimit
end FengWangKac.Boltzmann
