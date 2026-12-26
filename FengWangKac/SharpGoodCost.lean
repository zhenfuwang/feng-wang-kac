import FengWangKac.SharpFluxScales

/-!
# A radius-independent entropy majorant for the projected flux

The three costs depend only on the bounds on the profile, the energy
threshold, the covariance lower bound and the dissipation budget.
-/

noncomputable section
open MeasureTheory Real Finset
open scoped InnerProductSpace

namespace FengWangKac.Sharp

theorem good_flux_cost (G H K l A c ε : ℝ) (hK : 0 < K) (hl : 0 < l) (hA : 0 < A)
    (hc : 0 < c) (hε : 0 < ε) :
    ∃ C > (0:ℝ), ∀ {N : ℕ}, 0 < N → ∀ (f : Velocity → ℝ) (F : Configuration N → ℝ),
      GaussianProfile l A f → ContDiff ℝ (1+1) f → FluxBounds f G H →
      EntropyPair F (tensorDensity f) → Function.support F ⊆ lowEnergy K N →
      ∀ R, 0 < R → ∃ U, EntropyCost F (tensorDensity f) U C ∧
        ∀ V ∈ lowEnergy K N, c ≤ (∑ i, particleWeights V i)/N →
        c ≤ covarianceKappa (particleWeights V) (centered (particleWeights V) V) →
        ∀ p, -(∑ i, ⟪p i,projectedTest V (smallFluxTest f R V) i⟫_ℝ) ≤
          2*ε * collisionForm V p + U V := by
  let t := 2 * energyTilt (max A l⁻¹)
  let M := gaussianMomentBound (max A l⁻¹)
  have ht : 0 < t := by unfold t energyTilt; positivity
  have hM : 0 < M := by unfold M gaussianMomentBound energyTilt; positivity
  obtain ⟨B₀,hB₀,_,hfield⟩ := ProjectedDefect.field_bounds G H l A hl hA
  let B := max B₀ (3*G+5*H)
  have hB : 0 < B := hB₀.trans_le (le_max_left _ _)
  obtain ⟨L,hL,Z,hZ,hcrowd⟩ := crowd_scale ht hM
  obtain ⟨b,hb,X,hX,hvec⟩ := vector_scale G H ht hM hK
  obtain ⟨r,hr,Y,hY,hrad⟩ := radial_scale G H ht hM hK hL hB
  have hd : 0 < dualFactor c ε := by unfold dualFactor; positivity
  refine ⟨dualFactor c ε * (K/b*X+K/r*Y) + |crowdFactor G H B K L c ε| * Z, by positivity,?_⟩
  intro N hN f F hf hdif h he hs R hR
  have hm (v : Velocity) : ‖smallMeanFlux f R v‖ + |⟪v,smallMeanFlux f R v⟫_ℝ| ≤ B :=
    ((hfield f hf hdif h R hR).values v).trans (le_max_left _ _)
  have hF : RadialBound f G H R B :=
    ⟨le_max_right _ _,fun v => (le_add_of_nonneg_left (norm_nonneg _)).trans (hm v)⟩
  have hw : 0 ≤ crowdFactor G H B K L c ε :=
    add_nonneg (mul_nonneg hd.le (rowCost_nonneg _ _ _))
      (div_nonneg (mul_nonneg (h.tailPairConstant_nonneg hε) hK.le) (by norm_num))
  have e := hf.exponentialEnergy hl hA
  have hx := (hvec hN f F e h he R).scale (div_nonneg hK.le hb.le)
  have hy := (hrad hN f F e h he R hF).scale (div_nonneg hK.le hr.le)
  have hz := (hcrowd hN f F e hf.pos he K hs).scale hw
  rw [abs_of_nonneg hw]
  refine ⟨fluxCost G H B K L c ε b r f R,((hx.add hy).scale hd.le).add hz,?_⟩
  intro V hv
  exact projected_cost hN hv h hF hB
    (fun v => (le_add_of_nonneg_right (abs_nonneg _)).trans (hm v)) hK hL hb hr hc hε

end FengWangKac.Sharp
