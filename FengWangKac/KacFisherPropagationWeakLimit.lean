import FengWangKac.KacFisherPropagationEndpoint

/-!
# From simultaneous weak-star convergence to the particle law

The limiting linear functionals have bounded density representatives
in the reference measure. Adding the stationary center back gives a
positive trajectory, solves the weak master equation, and identifies
the initial density. Compact energy tests then give mass one.
-/

noncomputable section
open MeasureTheory Real Filter Set
open scoped ContDiff Topology

namespace FengWangKac.KacFisherPropagation

variable {N : ℕ} {F : Configuration N → ℝ} {W R : RadialWeight N}
  {P : Level → ℕ → Configuration N → ℝ} {G : ℝ → Configuration N → ℝ}
  {v : Lp ℝ 1 W.law →L[ℝ] ℝ}

def Represents (R : RadialWeight N) (a : KacEuler.Trajectory W.test W.generator v)
    (G : ℝ → Configuration N → ℝ) :=
  ∀ (t : ℝ) (φ : Configuration N → ℝ) (hφ : Integrable φ W.law), Integrable φ R.law →
    Integrable (fun V => φ V * G t V) ∧
    (∫ V, φ V * G t V) = (∫ V, φ V * R.density V) + a.value t (hφ.toL1 φ)

theorem represent (R : RadialWeight N) (a : KacEuler.Trajectory W.test W.generator v) :
    ∃ G : ℝ → Configuration N → ℝ, Represents R a G ∧
      ∀ t, ∀ᵐ V ∂volume, |G t V - R.density V| ≤ W.density V := by
  choose u hu hb he using fun t => KacDual.represent (a.value t) (a.bounded t)
  refine ⟨fun t V => R.density V + u t V * W.density V,?_,?_⟩
  · intro t φ hφ hφ'
    rw [he t φ hφ]
    exact W.centered_integral R hφ hφ' (hu t) (hb t)
  · intro t
    filter_upwards [W.ae_iff.mp (hb t)] with V h
    rw [add_sub_cancel_left,abs_mul,abs_of_pos (W.pos V)]
    exact mul_le_of_le_one_left (W.pos V).le h

variable {a : KacEuler.Trajectory W.test W.generator v}

theorem Represents.integrable (r : Represents R a G) (t : ℝ) : Integrable (G t) := by
  simpa only [one_mul] using (r t _ (integrable_const (1 : ℝ)) (integrable_const (1 : ℝ))).1

theorem Represents.endpoint [NeZero N] (r : Represents R a G) (w : Window F W R)
    (p : Orbit F P) (hl : ∀ t y, Tendsto (fun j => p.dual W R j (frameIndex j t) y)
      stages (𝓝 (a.value t y))) : Endpoint P G := by
  intro t ht φ hφ hk
  have hi : Integrable φ W.law := hφ.integrable_of_hasCompactSupport hk
  have hj : Integrable φ R.law := hφ.integrable_of_hasCompactSupport hk
  rw [(r t φ hi hj).2]
  refine (tendsto_const_nhds.add (hl t (hi.toL1 φ))).congr' ?_
  filter_upwards [w.readout p hk hi hj t] with j he
  exact (he _ (frameIndex_le j ht)).symm

theorem Represents.weak (r : Represents R a G) (φ : Configuration N → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hk : HasCompactSupport φ) (t : ℝ) (ht : 0 ≤ t) :
    (∀ᵐ s ∂volume.restrict (Icc 0 t), Integrable (fun V => kacGenerator φ V * G s V)) ∧
      IntervalIntegrable (fun s => ∫ V, kacGenerator φ V * G s V) volume 0 t ∧
      (∫ V, φ V * G t V) = (∫ V, φ V * G 0 V) +
        ∫ s in (0 : ℝ)..t, ∫ V, kacGenerator φ V * G s V := by
  let x : KacTest.space N := ⟨φ,hφ,hk⟩
  have hp (s : ℝ) : (∫ V, φ V * G s V) =
      (∫ V, φ V * R.density V) + a.value s (W.test x) :=
    (r s φ (W.test_integrable x) (R.test_integrable x)).2
  have hg (s : ℝ) := r s (kacGenerator φ) (W.generator_integrable x) (R.generator_integrable x)
  have he (s : ℝ) : (∫ V, kacGenerator φ V * G s V) = a.value s (W.generator x) := by
    have hz : (∫ V, kacGenerator φ V * R.density V) = 0 :=
      (kacGenerator_integral_weighted hφ hk R.smooth).2
    rw [(hg s).2,hz,zero_add]
    rfl
  obtain ⟨hi,he'⟩ := a.equation W.denseRange_test x t ht
  refine ⟨ae_of_all _ (fun s => (hg s).1),?_,?_⟩
  · simp_rw [he]
    exact hi
  · simp_rw [hp,he,he',a.initial,add_assoc]

theorem Window.weak_limit [NeZero N] (w : Window F W R) (p : Orbit F P)
    (hf : Continuous F) (hm : (∫ V, F V) = 1) :
    ∃ G : ℝ → Configuration N → ℝ, IsWeakKacSolution G ∧ G 0 =ᵐ[volume] F ∧ Endpoint P G ∧
      ∀ t, ∀ᵐ V ∂volume, |G t V - R.density V| ≤ W.density V := by
  obtain ⟨v,a,hl⟩ := w.dual_limit p hf
  obtain ⟨G,r,hb⟩ := represent R a
  have e := r.endpoint w p hl
  have h₀ := e.initial p hf (r.integrable 0)
  refine ⟨G,⟨?_,?_,r.weak⟩,h₀,e,hb⟩
  · intro t _
    filter_upwards [hb t] with V h
    linarith only [(abs_le.mp h).1,w.gap V]
  · intro t ht
    refine (integral_eq_of_compact_energy (r.integrable t) (r.integrable 0) ?_).trans
      ((integral_congr_ae h₀).trans hm)
    intro ψ hψ hk
    have h := (r.weak (ψ ∘ energy) (hψ.comp contDiff_energy)
      (hasCompactSupport_comp_energy hk) t ht).2.2
    simpa [kacGenerator_comp_energy (hψ.differentiable (by simp))] using h

end FengWangKac.KacFisherPropagation
