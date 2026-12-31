import FengWangKac.BoltzmannHSUuMoving

/-! # Continuity of entropy slopes tested against the angular collision law -/
noncomputable section
open MeasureTheory Real Set Filter Metric
open scoped ENNReal InnerProductSpace Topology ContDiff

namespace FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
open JointEntropyPair Sharp Sums InformationTheory LongTime Appendix Relaxation

variable {c C a A L B K K' M R U T r s d δ ε τ γ l D ν₀ κ η ρ θ α : ℝ}
variable {f g : Velocity → ℝ} {v w z : Velocity} {b : Angular} {β : ℝ → ℝ}
variable {u : ℝ → Velocity → ℝ} {x y : ℝ} {n j : ℕ}
variable {b' b₁ b₂ : Angular} {γ₀ γ₁ γ₂ k k' m h X Y P N G Z V σ d₀ p q τ₀ η₀ : ℝ}
variable {t Λ I : ℝ} {X₀ : Spin}
variable {φ : ℕ → ℕ} {S : Scheme b γ f}
open Fisher Fisher.Temporal
variable {K₀ D₀ : ℝ} {f₀ f₁ g₀ g₁ ψ : Velocity → ℝ} {W : Rate}
theorem rate_gap (h : S.Limit φ u) (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hr : 0 ≤ r) (hd : 0 ≤ d) (he : Expected (full b γ).law
      (fun x => |logarithmic (u s) (u t) x - logarithmic (u r) (u d) x|) K) :
    |rate b γ (u s) (u t) - rate b γ (u r) (u d)| ≤ K := by
  rw [rate,rate,← integral_sub (logarithmic_int h hs ht) (logarithmic_int h hr hd)]
  exact abs_integral_le_integral_abs.trans he.le

theorem close (h : S.Limit φ u) (ht : 0 ≤ t) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[Ici 0] t, ∀ r ≥ 0,
      |rate b γ (u t) (u r) - rate b γ (u s) (u r)| ≤ ε := by
  obtain ⟨K,hk⟩ := controls h
  obtain ⟨c,hc,A,_,hl⟩ := h.fisher_solution.floor (t+1) (by linarith)
  let δ := ε/(K+K)
  have hK := hk.pos
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hd := ((distance_zero h ht).const_mul (penalty c A δ)).const_mul (δ⁻¹^3)
  rw [mul_zero,mul_zero] at hd
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show t < t+1 by linarith)),hd.eventually (gt_mem_nhds zero_lt_one)]
    with s hs hs' hd'
  intro r hr
  have ha := surplus_admissible (h.density t ht) (h.density s hs) hc
    (hl t ⟨ht,by linarith⟩) (hl s ⟨hs,le_of_lt hs'⟩) hδ (le_of_lt hd')
  exact (rate_gap h ht hr hs hr (moving h hk ht hs hr hδ ha)).trans_eq
    (div_mul_cancel₀ ε (by positivity))

theorem fixed_continuous (h : S.Limit φ u) (hs : 0 ≤ s) :
    ContinuousOn (fun r => rate b γ (u s) (u r)) (Ici 0) := by
  intro t ht
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨K,hk⟩ := controls h
  obtain ⟨c,hc,A,_,hl⟩ := h.fisher_solution.floor s hs
  let δ := (ε/2)/((K+K)+(K+K))
  have hK := hk.pos
  have hδ : 0 < δ := by dsimp only [δ]; positivity
  have hd := (gap_zero h ht).const_mul (allowance c A δ)
  rw [mul_zero] at hd
  filter_upwards [self_mem_nhdsWithin,hd.eventually (gt_mem_nhds (half_pos hε))]
    with r hr hr'
  rw [Real.dist_eq,abs_sub_comm]
  have hg := rate_gap h hs ht hs hr
    (fixed_gap h hk hs ht hr hc (hl s ⟨hs,le_rfl⟩) hδ)
  have he : δ*((K+K)+(K+K)) = ε/2 := div_mul_cancel₀ _ (by positivity)
  exact hg.trans_lt ((add_lt_add_of_lt_of_le hr' he.le).trans_eq (add_halves ε))

theorem rate_continuous (h : S.Limit φ u) :
    ContinuousOn (fun p : ℝ × ℝ => rate b γ (u p.1) (u p.2)) (Ici 0 ×ˢ Ici 0) := by
  rintro ⟨s,t⟩ ⟨hs,ht⟩
  have hf : Tendsto Prod.fst (𝓝[Ici 0 ×ˢ Ici 0] (s,t)) (𝓝[Ici 0] s) :=
    continuous_fst.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.1)
  have hg : Tendsto Prod.snd (𝓝[Ici 0 ×ˢ Ici 0] (s,t)) (𝓝[Ici 0] t) :=
    continuous_snd.continuousWithinAt.tendsto_nhdsWithin (fun _ hp => hp.2)
  have hx := ((fixed_continuous h hs t ht).tendsto.comp hg)
  rw [ContinuousWithinAt,Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [self_mem_nhdsWithin,hf.eventually (close h hs (half_pos hε)),
    (Metric.tendsto_nhds.mp hx _ (half_pos hε))] with p hp ha hb
  have hh := ha p.2 hp.2
  rw [← Real.dist_eq,dist_comm] at hh
  exact (dist_triangle _ _ _).trans_lt ((add_lt_add_of_le_of_lt hh hb).trans_eq (add_halves ε))

theorem diagonal_continuous (h : S.Limit φ u) :
    ContinuousOn (fun s => rate b γ (u s) (u s)) (Ici 0) :=
  (rate_continuous h).comp (continuousOn_id.prodMk continuousOn_id)
    (fun _ hs => ⟨hs,hs⟩)

end FengWangKac.Boltzmann.Continuation.Viscosity.StrongLimit
