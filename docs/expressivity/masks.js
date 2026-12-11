// Visible keys for one query. Source wording stays on each model specification.
const AtlasMasks = (() => {
  const full = "mask.full", causal = "mask.causal", causalExcludingSelf = "mask.causal-excluding-self";
  const future = "mask.future", futureExcludingSelf = "mask.future-excluding-self", self = "mask.self";
  const causalExcept = "mask.causal-except", any = "query.any";
  const definitions = {
    [full]: ["Full", "K"],
    [causal]: ["Causal", "{j ∈ K ∣ j ≤ i}"],
    [causalExcludingSelf]: ["Causal, excluding self", "{j ∈ K ∣ j < i}"],
    [future]: ["Future", "{j ∈ K ∣ j ≥ i}"],
    [futureExcludingSelf]: ["Future, excluding self", "{j ∈ K ∣ j > i}"],
    [self]: ["Self only", "{i}"],
    [causalExcept]: ["Causal with exclusions", "{j ∈ K ∣ j ≤ i} ∖ Eᵢ"],
  };
  const F = "{j ∣ 1 ≤ j ≤ N}", P = "{j ∣ 1 ≤ j ≤ i}", S = "{j ∣ 1 ≤ j < i}";
  const R = "{j ∣ i < j ≤ N}", I = "{j ∣ i ≤ j ≤ N}";
  const sourceWordings = {[F]:full, [P]:causal, [S]:causalExcludingSelf, [R]:futureExcludingSelf, [I]:future,
    "{i}":self, "self only":self, [P+" ∖ Eᵢ"]:causalExcept};
  // The domain, attention site and scope of a choice are part of its meaning.
  const profiles = {};
  function profile(key, wording, label, sites) {
    const id = "mask-profile."+key;
    sourceWordings[wording] = id;
    profiles[id] = {label, sites};
  }
  function choice(key, wording, label, masks, scope="unspecified") {
    profile(key, wording, label, [{site:"self", masks, scope}]);
  }
  choice("causal-self-choice",P+" or "+S,"Causal with or without self",[causal,causalExcludingSelf]);
  choice("direction-excluding-self",S+" or "+R,"Causal or future, excluding self",[causalExcludingSelf,futureExcludingSelf]);
  choice("causal-or-future",P+" or "+I,"Causal or future",[causal,future]);
  choice("causal-or-full",P+" or "+F,"Causal or full",[causal,full]);
  sourceWordings["causal or full visibility"] = sourceWordings[P+" or "+F];
  choice("direction-per-head",S+" or "+R+" or self (per head)","Causal excluding self, future excluding self, or self only per head",[causalExcludingSelf,futureExcludingSelf,self],"head");
  choice("full-or-causal-per-layer",F+" or "+P+" by layer","Full or causal per layer",[full,causal],"layer");
  profile("supplied-prefix","all positions of supplied prefix","Full within supplied prefix",
    [{site:"self", domain:"supplied-prefix", masks:[full]}]);
  const encoderSelf={site:"encoder-self", masks:[full]};
  const cross={site:"cross", keyStream:"encoder", masks:[full]};
  const decoderSelf={site:"decoder-self", masks:[causal]};
  profile("encoder-keys","all encoder positions in cross-attention","Full encoder keys in cross-attention",[cross]);
  // In Pérez et al., equations (7), (8), (11), query i reads through i, including the seed.
  profile("encoder-decoder-seed","full encoder and cross-attention, decoder prefix including seed","Full encoder and cross-attention, causal decoder with seed",
    [encoderSelf,cross,{...decoderSelf,includeSeed:true}]);
  profile("encoder-decoder","full encoder and cross-attention, decoder prefix","Full encoder and cross-attention, causal decoder",
    [encoderSelf,cross,decoderSelf]);
  profile("aligned-causal","inclusive prefix in encoder, decoder and cross-attention","Causal at all three attention sites",
    [{...encoderSelf,masks:[causal]},decoderSelf,{...cross,masks:[causal],alignment:"query-position"}]);
  profile("null-keys","decoder prefix and full encoder input, each with null key","Causal decoder and full cross-attention, each with a null key",
    [{...decoderSelf,addNullKey:true},{...cross,addNullKey:true}]);

  const own = (obj,key) => Object.hasOwn(obj,key);
  const idFor = wording => own(sourceWordings,wording) ? sourceWordings[wording] : wording;
  function label(id) {
    if(id===any) return "Any";
    if(own(definitions,id)) return definitions[id][0];
    return own(profiles,id) ? profiles[id].label : id;
  }
  function describe(id) {
    if(own(definitions,id))return label(id)+" ("+id+") · V(i) = "+definitions[id][1];
    if(id===any)return "Any (query.any) · no mask filter";
    if(!own(profiles,id))return id;
    const sites=profiles[id].sites.map(site=>{
      const names={self:"Self-attention","encoder-self":"Encoder self-attention","decoder-self":"Decoder self-attention",cross:"Cross-attention"};
      const scope={head:"Each head",layer:"Each layer",unspecified:"Allowed masks"};
      const context=[scope[site.scope] || names[site.site]];
      if(site.domain==="supplied-prefix")context.push("over the supplied prefix");
      if(site.keyStream==="encoder")context.push("over encoder keys");
      if(site.alignment)context.push("aligned to the decoder query position");
      if(site.includeSeed)context.push("including the seed");
      const choices=site.masks.map(mask=>label(mask)+" ("+mask+")").join(" or ");
      return context.join(" ")+" — "+choices+(site.addNullKey?" plus the designated null key":"");
    });
    return label(id)+" ("+id+") · "+sites.join(" · ");
  }
  function indexed(wording,id=idFor(wording)){
    return own(definitions,id) || own(profiles,id) ? wording+" · Atlas: "+describe(id) : wording;
  }
  return {full,causal,causalExcludingSelf,future,futureExcludingSelf,self,causalExcept,any,definitions,profiles,sourceWordings,idFor,label,describe,indexed};
})();
