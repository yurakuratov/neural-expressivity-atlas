"use strict";

(async function configure() {
  const byId = id => document.getElementById(id);
  const root = byId("result-explorer");
  if (root.hidden) return;
  const FULL = AtlasMasks.full;
  const CAUSAL = AtlasMasks.causal;
  const MASK_ANY = AtlasMasks.any;
  const ANY = "Any";
  const parityId = "softmax-final-parity";
  const specs = {
    residual: ["Residuals", "Adds the input of a sublayer to its output.", ["present","absent"]],
    epsilon: ["Normalization ε", "The stabilizer in the denominator of layer normalization. It has no role when normalization is absent.", ["not applicable","0","fixed positive ε","length-dependent ε"]],
    mask: ["Visible keys", "The positions available to a query before computing attention weights and accumulating values.", Object.keys(AtlasMasks.definitions)],
    rule: ["Attention", "How scores on visible positions become weights. Average hard splits weight equally across maximizers.", ["softmax", "average hard", "leftmost hard", "rightmost hard"]],
    score: ["Score", "The function of the query and key used to assign an attention score."],
    pool: ["Value aggregation", "How a head combines the values of visible tokens."],
    pe: ["Position features", "The position information supplied at input. For the PARITY encoder N includes CLS, i starts at zero and cos(πi) alternates sign.", ["none","binary absolute index","(i/N, cos(πi))"]],
    data: ["Stored activation datatype", "The number system used to represent activations. A datatype alone leaves operation and rounding rules to the other fields."],
    bits: ["Stored activation precision", "Bit budget per measured object in the original setup.", ["O(1)", "O(log n)", "O(n)"]],
    readPrecision: ["Final logit precision", "Round the scalar at CLS after the linear projection and before the sigmoid. The internal computation uses its own precision.", ["exact real","nearest 1/16, ties to even"]],
    norm: ["Normalization", "The transformation applied to a layer’s activations.", ["none","layer normalization"]],
    depth: ["Depth", "Number of layers in one forward pass.", ["1","2","3","4"]],
    heads: ["Head count", "Number of parallel attention heads per layer.", ["1","2","4","8"]],
    width: ["Hidden width", "Number of coordinates in a token’s hidden state.", ["9","16","64"]],
    channel: ["Feedback channel", "What is fed back at each intermediate step.", ["none","discrete token","hidden vector"]],
    budget: ["Generated steps", "Number of intermediate generation steps allowed before the required output.", ["0","1","O(log n)","O(n)"]],
    loops: ["Repeated blocks", "Number of repeated applications of a block to the existing sequence.", ["0","1","O(log n)"]]
  };
  const headFields = ["mask","rule","score","pool","tie","accType","accBits","accFractional","accRule","round","roundAt","roundTie","sum"];
  const layerFields = [...headFields,"norm","residual","epsilon","activation","width","data","bits"];
  const displayValues = new Map([["(i/N, cos(πi))","i/N and alternating sign"],["softmax","Softmax"],["encoder only","Encoder only"],["none","None"],["present","Present"],["not applicable","Inapplicable"],["scaled dot product","Scaled dot product"]]);
  const describe = v => displayValues.get(v) || v;
  // The selector compares precision schedules; keep the catalog wording for the source note.
  const horizonBits = "O(log T) per scalar (Appendix A)";
  // N is overloaded across papers. These identifiers also keep saved edits stable.
  const lengthBasis = new Map([
    ["number of positions in the current evaluated sequence, including present markers, blanks and earlier generated items","log-evaluated-positions"],
    ["upper bound on the generated sequence length","log-generation-cap"],
    ["maximum input size in the problem family","log-problem-size-cap"],
    ["maximum input length","log-input-length-cap"],
  ]);
  const precisionLabel = new Map([
    ["log-evaluated-positions","Logarithmic in evaluated sequence length"],
    ["log-generation-cap","Logarithmic in the generated length cap"],
    ["log-problem-size-cap","Logarithmic in maximum problem size"],
    ["log-input-length-cap","Logarithmic in maximum input length"],
    ["O(log N)","O(log N) · length basis unspecified"],
    ["O(1) total bits; 2p bits in the source format","2p-bit fixed point · constant precision"],
    ["O(log n) total bits; 2p bits in the source format","2p-bit fixed point · logarithmic precision"],
    ["O(log n)", "O(log n) · input length"],
    ["O(log T)", "O(log T) per scalar · simulator input horizon"],
    ["O(log(n + T))", "O(log(n + T)) · input length + decoding steps"],
    ["O(log(n + t))", "O(log(n + t)) · input length + simulated RAM steps"],
    ["O(log T(n))", "O(log T(n)) · simulated machine time bound"],
    ["p", "p bits · setup parameter"],
    ["unbounded", "Unbounded bit width"],
    ["unrestricted by definition", "Arbitrary precision allowed by definition"],
  ]);
  function precisionChoice(value,variant){
    if(value===horizonBits) return "O(log T)";
    if(value==="O(log N)" && variant.precisionLength) return lengthBasis.get(variant.precisionLength) || value+" · "+variant.precisionLength;
    return value;
  }
  const architectureLabels={"query.any":"Any","not yet indexed":"Not yet indexed","unspecified by source":"Unspecified by source"};
  const fieldValue=(key,value)=>key==="architecture" ? architectureLabels[value] : key==="mask" ? AtlasMasks.label(value) : key==="bits" ? precisionLabel.get(value) || value : describe(value);
  const element = (tag, text) => Object.assign(document.createElement(tag), { textContent:text });
  function link(url, title) {
    const a = element("a",title);
    a.href = url;
    return a;
  }
  const fetchData = async name => {
    const response = await fetch(name);
    if (!response.ok) throw Error(name);
    return response.json();
  };
  try {
    const [{fields,variants,architectureOptions},records,tasks] = await Promise.all(
      ["architectures.json","configuration-results.json","configuration-tasks.json"].map(fetchData)
    );
    for(const [id,option] of Object.entries(architectureOptions)) architectureLabels[id]=option.label;
    const query = new URLSearchParams(location.search);
    const pinId = query.get("result");
    if(pinId && !Object.hasOwn(records,pinId)) throw Error("Unknown result");
    const pin = pinId ? records[pinId] : null;
    const unindexed="unindexed";
    const missingSetup=pin && pin.setups.length===0;
    if(missingSetup)variants[unindexed]={title:"Setup not indexed for this result",values:{},family:"Paper audit",url:pin.origin};
    const originalSetup = missingSetup ? unindexed : pin && (query.get("fromSetup") ||
      (pin.setups.includes(query.get("setup")) ? query.get("setup") : pin.setups[0]));
    const originalTask = pin && (query.get("fromTask") || Object.keys(pin.tasks)[0] || "any");
    if(pin && ((!missingSetup && !pin.setups.includes(originalSetup)) ||
       (originalTask!=="any" && !Object.hasOwn(pin.tasks,originalTask)))) throw Error("Unknown theorem setup");
    const setupId = query.get("setup") || originalSetup || "indexed-xor";
    if(!Object.hasOwn(variants,setupId)) throw Error("Unknown architecture setup");
    const defaultTask = originalTask || "any";
    const taskSelect=byId("task-choice"), architecture=byId("architecture-choice");
    const hasSetup=setupId!==unindexed;
    byId("no-setup-record").hidden=hasSetup;
    for(const id of ["edit-scope","field-help","override-help"]) byId(id).hidden=!hasSetup;
    const parity = setupId==="fl-cc";
    const transformer = variants[setupId].family==="Transformer";
    byId("head-roles").hidden = !parity;
    const baseline = {...variants[setupId].values};
    if(baseline.mask){
      byId("mask-glossary").hidden=false;
      for(const [id,[label,formula]] of Object.entries(AtlasMasks.definitions)){
        byId("mask-definitions").append(element("dt",label+" · "+id),element("dd","V(i) = "+formula));
      }
    }
    const sourceBits=baseline.bits;
    if(sourceBits) baseline.bits=precisionChoice(sourceBits,variants[setupId]);
    if (parity) Object.assign(baseline, {
      residual:"present", epsilon:"not applicable", readPrecision:"exact real"
    });
    const names = [...new Set([...Object.keys(specs),...Object.keys(baseline)])].filter(k=>Object.hasOwn(baseline,k));
    const fieldName = k => specs[k]?.[0] || fields[k].label;
    const definition = k => specs[k]?.[1] || (fields[k].label+" — "+fields[k].unit+".");
    const optionsFor = k => k==="architecture" ? [...Object.keys(architectureOptions),"query.any"] : [...new Set([
      baseline[k], ...(specs[k]?.[2] || []),
      ...Object.values(variants).filter(v=>v.family===variants[setupId].family).map(v=>k==="bits"?precisionChoice(v.values[k],v):v.values[k])
        .filter(v=>v && !["not applicable","not yet indexed","unspecified by source"].includes(v)),
      k==="mask"?MASK_ANY:ANY
    ])];
    const choices=Object.fromEntries(names.map(k=>[k,optionsFor(k)]));
    const values=k=>choices[k];
    const numericMinimum={depth:1,width:1,heads:1,budget:0,loops:0};
    const validConstant=(k,v)=>Object.hasOwn(numericMinimum,k) && /^(0|[1-9]\d{0,5})$/.test(v) && Number(v)>=numericMinimum[k];
    const setOptions = (select, entries) => select.replaceChildren(...entries.map(([id,label])=>new Option(label,id)));
    const sortedChoices = rows=>Object.entries(rows).map(([id,r])=>[id,r.title]).sort((a,b)=>a[1].localeCompare(b[1]));
    const families=new Map();
    for(const [id,title] of sortedChoices(variants)){
      const family=variants[id].family;
      if(!families.has(family)) families.set(family,Object.assign(document.createElement("optgroup"),{label:family}));
      families.get(family).append(new Option(title,id));
    }
    architecture.replaceChildren(...[...families.values()].sort((a,b)=>a.label.localeCompare(b.label)));
    architecture.value=setupId;
    setOptions(taskSelect,[["any","Any task"],...sortedChoices(tasks)]);
    function restoreTask(){
      const id=new URLSearchParams(location.search).get("task") || defaultTask;
      if(id!=="any" && !Object.hasOwn(tasks,id)) throw Error("Unknown task");
      taskSelect.value=id;
    }
    const scopeSelect=byId("edit-scope"), help=byId("show-definitions");
    if(!transformer) scopeSelect.querySelector('[value="head"]').remove();
    const resultUrl=(id,r)=>r.origin || "result-"+id+".html";
    const taskName=k=>k==="any"?"Any task":tasks[k].title;
    function pinUrl(id,r,model,task) {
      const q=new URLSearchParams({result:id,setup:model,fromSetup:model});
      if(Object.hasOwn(r.tasks,task)) q.set("fromTask",task);
      return "configure.html?"+q;
    }
    if(pin){
      byId("pinned-comparison").hidden=false;
      byId("original-result").href=resultUrl(pinId,pin);
      byId("original-result").textContent=pin.title;
      byId("original-claim").textContent=pin.claim;
      byId("starting-evidence").textContent=[pin.label,pin.verification!==pin.label && pin.verification].filter(Boolean).join(" · ");
      const source=byId("original-source");
      if(!missingSetup)source.append(link(variants[originalSetup].url,variants[originalSetup].title));
      for(const [id,title] of Object.entries(pin.tasks)) source.append(" · ",tasks[id].url?link(tasks[id].url,title):title);
      if(pin.source) source.append(source.hasChildNodes()?" · ":"",link(pin.source,"Paper "+pin.paper+" · "+pin.locator));
      if(pin.roles.target) source.append(" · Target: ",link("compare.html?left="+pin.roles.target,variants[pin.roles.target].title));
      source.append(element("p",pin.scope));
      if(variants[originalSetup]?.architecture) source.append(element("p","Architecture · "+variants[originalSetup].architecture.text));
      if(pin.condition) source.append(element("p","Conditional on "+pin.condition));
    }
    const layer=byId("layer-index"), head=byId("head-index");
    const edits = new Map();
    const key = (scope,k)=>scope+"."+k;
    const layerScope = i=>"L"+i;
    const headScope = (i,h)=>"L"+i+"H"+h;
    function resolved(k,i,h) {
      return edits.get(key(headScope(i,h),k)) ?? edits.get(key(layerScope(i),k)) ?? edits.get(key("stack",k)) ?? baseline[k];
    }
    function scopeName(s) {
      if (s==="stack") return "Stack";
      const [,i,h]=s.match(/^L(\d+)(?:H(\d+))?$/);
      return "Layer "+i+(h?" · Head "+h:"");
    }
    const activeScope = ()=>scopeSelect.value==="head"?headScope(layer.value,head.value):scopeSelect.value==="layer"?layerScope(layer.value):"stack";
    function size(k) {
      const value=resolved(k);
      return /^\d+$/.test(value)?Number(value):null;
    }
    function allowed(s,k) {
      if (!names.includes(k) || (!transformer && s.includes("H"))) return false;
      if (s==="stack") return true;
      const m=/^L([1-9]\d{0,5})(?:H([1-9]\d{0,5}))?$/.exec(s);
      return m && (m[2]?headFields:layerFields).includes(k) && (!size("depth") || +m[1]<=size("depth"))
        && (!m[2] || !size("heads") || +m[2]<=size("heads"));
    }
    function loadEdits() {
      edits.clear();
      const params=new URLSearchParams(location.search);
      const oldArchitecture={"encoder only":"transformer.encoder-only","decoder only":"transformer.decoder-only","encoder–decoder":"transformer.encoder-decoder","Any":"query.any"};
      const saved=params.get("stack.architecture");
      if(parity && Object.hasOwn(oldArchitecture,saved)){
        params.set("stack.architecture",oldArchitecture[saved]);
        history.replaceState(null,"","?"+params+location.hash);
      }
      const entries=[...params].filter(([k])=>k.includes("."));
      // Resolve stack topology before validating layer and head addresses.
      entries.sort(([a],[b])=>Number(b.startsWith("stack."))-Number(a.startsWith("stack.")));
      for (const [id,stored] of entries) {
        const [scope,k,...extra]=id.split(".");
        const value=k==="bits"?precisionChoice(stored,variants[setupId]):stored;
        // Older cross-setup edits saved N without recording which length it denoted.
        const legacyLength=k==="bits" && value==="O(log N)" && transformer;
        if (extra.length || !allowed(scope,k)) throw Error("Invalid configuration edit: "+id);
        if (!values(k).includes(value) && !validConstant(k,value) && !legacyLength) {
          if (k==="mask") throw Error("Unknown mask ID “"+stored+"” in "+id+". Choose a canonical ID from the Visible keys field.");
          throw Error("Invalid configuration edit: "+id);
        }
        if(scope!=="stack" || value!==baseline[k]) edits.set(id,value);
      }
    }
    function selectionQuery(model=setupId,task=taskSelect.value,includePin=true) {
      const q=new URLSearchParams({setup:model,task});
      if(pin && includePin){
        q.set("result",pinId);
        q.set("fromSetup",originalSetup);
        q.set("fromTask",originalTask);
      }
      if(model===setupId) for(const [id,v] of edits) q.set(id,v);
      return q;
    }
    function persist(){ history.pushState(null,"","?"+selectionQuery()); }
    architecture.onchange=()=>location.assign("?"+selectionQuery(architecture.value));
    taskSelect.onchange=()=>{persist();draw();};
    byId("unpin").onclick=()=>location.assign("?"+selectionQuery(hasSetup?setupId:"indexed-xor",taskSelect.value,false));
    byId("restore-pin").onclick=()=>location.assign(pinUrl(pinId,pin,originalSetup,originalTask));
    const groups = [
      ["Input encoding and readout", ["input","alphabet","markers","length","evaluated","read","decoder"]],
      [transformer?"Architecture and attention":"Architecture and parameters", ["pe","rule","mask","score","residual","norm","epsilon","activation","normAt","inject","tie","pool","local"]],
      ["Execution and feedback", ["channel","budget","loops","history","padding","payload","deadline"]],
      ["Resources and uniformity", ["depth","width","heads","dependence","params","layers","positions","steps"]],
      ["Numerical semantics", ["readPrecision","data","object","bits","weightType","accType","round","overflow",
        ...names.filter(k=>fields[k]?.group==="Precision and arithmetic")]]
    ];
    const assigned = new Set(["architecture",...groups.flatMap(([,keys])=>keys)]);
    groups.push(["Additional setup fields", names.filter(k=>!assigned.has(k))]);
    const controls = new Map();
    const sections = [];
    function createControl(k,grid) {
      const cell=element("div","");
      const label=element("label",fieldName(k));
      const select=document.createElement("select");
      select.id="setting-"+k;
      label.htmlFor=select.id;
      select.add(new Option("",""));
      for(const v of values(k)) select.add(new Option(fieldValue(k,v),v));
      cell.append(label,select);
      let form;
      if(Object.hasOwn(numericMinimum,k)) {
        select.add(new Option("Custom integer…","custom"));
        form=document.createElement("form");
        form.hidden=true;
        const input=document.createElement("input");
        Object.assign(input,{type:"number",min:numericMinimum[k],max:999999,required:true,step:1});
        input.setAttribute("aria-label","Custom "+fieldName(k).toLowerCase());
        form.append(input,element("button","Apply"));
        form.onsubmit=event=>{
          event.preventDefault();
          if(validConstant(k,input.value)) {
            edits.set(key(activeScope(),k),input.value);
            commit();
            select.focus();
          }
        };
        cell.append(form);
      }
      let note;
      if(k!=="architecture"){
        note=element("p","");
        note.id="definition-"+k;
        select.setAttribute("aria-describedby",note.id);
        cell.append(note);
      }
      grid.append(cell);
      select.onchange=()=>{
        if(select.value==="custom"){
          form.hidden=false;
          form.elements[0].focus();
          return;
        }
        const id=key(k==="architecture"?"stack":activeScope(),k);
        if(select.value && !(k==="architecture" && select.value===baseline[k])) edits.set(id,select.value); else edits.delete(id);
        commit();
      };
      controls.set(k,{cell,select,form,note});
    }
    byId("whole-model").hidden=!transformer;
    if(transformer) createControl("architecture",byId("whole-model"));
    for(const [title,keys] of groups) {
      const visibleKeys=[...new Set(keys)].filter(k=>names.includes(k));
      if(!visibleKeys.length) continue;
      const section=document.createElement("details");
      section.open=title.startsWith("Architecture and");
      const grid=element("div","");
      grid.className="setup-fields";
      section.append(element("summary",title),grid);
      const extraKeys = title==="Architecture and attention" ? ["normAt","inject","tie","pool","local"] : [];
      const extraGrid=element("div","");
      extraGrid.className="setup-fields";
      visibleKeys.forEach(k=>createControl(k,extraKeys.includes(k)?extraGrid:grid));
      if(extraGrid.childElementCount){
        const extra=document.createElement("details");
        extra.append(element("summary","More attention and layer fields"),extraGrid);
        section.append(extra);
        sections.push({section:extra,keys:visibleKeys.filter(k=>extraKeys.includes(k))});
      }
      byId("field-groups").append(section);
      sections.push({section,keys:visibleKeys});
    }
    function renderControls() {
      byId("scope-indexes").hidden=scopeSelect.value==="stack";
      byId("head-label").hidden=scopeSelect.value!=="head";
      for(const [input,k] of [[layer,"depth"],[head,"heads"]]) {
        input.max=size(k)||999999;
        const v=Number(input.value);
        input.value=Number.isInteger(v)?Math.max(1,Math.min(v,+input.max)):1;
      }
      const scope=activeScope();
      for(const [k,{cell,select,form,note}] of controls) {
        if(k==="architecture"){
          const original=variants[setupId].architecture, value=resolved(k);
          const entries=values(k).map(id=>[id,fieldValue(k,id)]);
          if(!architectureOptions[original.value]) entries.unshift(["",fieldValue(k,original.value)]);
          setOptions(select,entries);
          select.value=values(k).includes(value)?value:"";
          continue;
        }
        cell.hidden=!allowed(scope,k);
        if(cell.hidden) continue;
        const parent=scope==="stack"?baseline[k]:scopeSelect.value==="head"?resolved(k,+layer.value):resolved(k);
        select.options[0].textContent=(scope==="stack"?"":"Inherit · ")+fieldValue(k,parent);
        const value=edits.get(key(scope,k)) || "";
        const baselineOption=[...select.options].find(o=>o.value===baseline[k]);
        if(scope==="stack" && value!==baseline[k]) baselineOption?.remove();
        else if(!baselineOption) select.add(new Option(fieldValue(k,baseline[k]),baseline[k]),1);
        if(value && ![...select.options].some(o=>o.value===value)) select.add(new Option(fieldValue(k,value),value));
        select.value=value;
        if(form) form.hidden=true;
        if(k==="mask"){
          const effective=value || parent, wording=variants[setupId].maskWording;
          note.hidden=false;
          note.textContent=AtlasMasks.describe(effective);
          if(wording){
            const original=element("span","Indexed wording: "+wording);
            if(effective!==baseline.mask)original.append(" · Atlas: "+AtlasMasks.describe(baseline.mask));
            original.append(" · ",link(variants[setupId].url,"Model and sources"));
            note.append(original);
          }
          if(help.checked)note.append(element("span","K is the supplied key domain, i the query position, and Eᵢ the exclusions specified for that query. "+definition(k)));
        }else note.hidden=!help.checked;
        if(!help.checked) continue;
        if(k!=="mask") note.textContent=definition(k)+
          " Starting value: "+(k==="bits"?sourceBits:describe(baseline[k]))+". Effective here: "+fieldValue(k,value || parent)+".";
        const n=size("depth"), h=size("heads");
        if(headFields.includes(k) && n && h && n*h<=16){
          for(let i=1;i<=n;i++){
            const row=[];
            for(let j=1;j<=h;j++) row.push("H"+j+" "+fieldValue(k,resolved(k,i,j)));
            note.append(element("span","Layer "+i+" · "+row.join(" / ")));
          }
        }
      }
      for(const {section,keys} of sections) section.hidden=keys.every(k=>controls.get(k).cell.hidden);
    }
    function nontrivial() {
      return [...edits].filter(([id,v])=>{
        const [s,k]=id.split(".");
        const m=s.match(/^L(\d+)H/);
        const parent=s==="stack"?baseline[k]:m?resolved(k,+m[1]):resolved(k);
        return v!==parent;
      });
    }
    // Exact integer ratios at c = ln(2): favored and disfavored weights are 4:1.
    function trace(word,masks,round) {
      const n=word.length+1,k=[...word].filter(b=>b==="1").length;
      const even=Math.ceil(n/2),odd=n-even;
      function weight(mask,favorsOdd) {
        if(mask!==FULL) return [Number(k===0),1]; // the query is CLS
        const favored=favorsOdd?odd:even;
        return [Boolean(k%2)===favorsOdd?4:1,4*favored+n-favored];
      }
      const [a,b]=weight(masks[0],true),[c,d]=weight(masks[1],false);
      let num=a*d-b*c, den=n*b*d;
      if(round){
        const floor=Math.floor(16*num/den),rem=16*num-floor*den;
        num=floor+Number(2*rem>den || (2*rem===den && floor%2!==0)); den=16;
      }
      function gcd(x,y){return y?gcd(y,x%y):x;}
      const g=gcd(Math.abs(num),den);
      return {value:den/g===1?String(num/g):num/g+"/"+(den/g),accept:num>0};
    }
    function showTrace(masks,round) {
      byId("input-trace").hidden=false;
      const w=byId("trace-word").value, out=byId("trace-output");
      if(!/^[01]*$/.test(w)){out.textContent="Use zeros and ones, or leave the word empty.";return;}
      const original=trace(w,[FULL,FULL],false), edited=trace(w,masks,round);
      const display=x=>x.value+" → "+(x.accept?"accept":"reject");
      out.textContent="At c = ln 2, with "+(w.length+1)+" positions including CLS. Published: "+display(original)+". Selected: "+display(edited)+".";
    }
    function parityMatch(changes){
      const other=changes.some(([id])=>!["mask","readPrecision"].includes(id.split(".")[1]));
      if(other) return null;
      const defined=[FULL,CAUSAL,AtlasMasks.self];
      const masks=[resolved("mask",2,1),resolved("mask",2,2)];
      const precision=resolved("readPrecision");
      const first=resolved("mask",1,1),idle=resolved("mask",1,2);
      if(first!==FULL || !defined.includes(idle) || !masks.every(m=>defined.includes(m)) || precision===ANY){
        const admitsFull=[first,idle,...masks].every(m=>m===FULL || m===MASK_ANY) && ["exact real",ANY].includes(precision);
        if(first===FULL && idle===MASK_ANY && masks.every(m=>m===FULL) && precision==="exact real")
          return {label:"Conditional deduction",why:"The zero-valued head preserves every logit whenever its attention aggregate is defined."};
        if(admitsFull) return {label:"Matching completion",why:"Full visibility and an exact readout recover the published witness. Any also admits choices outside that proof."};
        return {outside:true,why:"Mask or readout coverage undetermined. The published count uses the full average of token and CLS indicators; each attention average must be defined."};
      }
      const round=precision==="nearest 1/16, ties to even";
      const traceSettings={masks,round};
      if(!round && masks.every(m=>m===FULL))
        return {label:changes.length?"Final PARITY · Derived":records[parityId].label,traceSettings,
          why:changes.length?"Layer 1 still counts k/N and 1/N. Its zero-valued head adds zero for every defined mask, preserving the published logits.":records[parityId].claim};
      const w=["1","11","1000000"].find(w=>trace(w,masks,round).accept!==([...w].filter(x=>x==="1").length%2===1));
      const score=trace(w,masks,round);
      return {outside:true,traceSettings,why:"Final PARITY · this construction fails (Derived). Layer 1 still computes the count and marker. At c = ln 2, input "+w+" gives logit "+score.value+" and the encoder "+(score.accept?"accepts an even":"rejects an odd")+" word. "+
        (masks.some(m=>m!==FULL)?"The restricted head sees only position zero at CLS.":"Rounding removes the positive margin.")};
    }
    function assess(id,r,changes){
      if(!r.setups.length)return {outside:true,why:"The audit has no indexed architecture setup to compare."};
      const same=r.setups.includes(setupId);
      const architectureEdit=changes.find(([key])=>key==="stack.architecture");
      if(architectureEdit && (same || architectureEdit[1]==="query.any")){
        const value=architectureEdit[1];
        if(value!=="query.any") return {outside:true,why:"Architecture changed from "+fieldValue("architecture",baseline.architecture)+" to "+fieldValue("architecture",value)+". The indexed result has no proof of transfer to this configuration."};
        const match=assess(id,r,changes.filter(entry=>entry!==architectureEdit));
        if(match.outside) return match;
        return {...match,label:"Matching completion",why:"Any architecture includes the indexed setup. "+match.why};
      }
      if(id===parityId && parity){
        const assessment=parityMatch(changes);
        if(assessment)return assessment;
      }
      if(r.tracking && ["track-orderless","track-indexed"].includes(setupId) &&
          changes.every(([id])=>["stack.pe","stack.mask"].includes(id))){
        const wanted=r.tracking.positions==="indexed"?"binary absolute index":"none";
        const pe=resolved("pe"),mask=resolved("mask"),reasons=[];
        if(pe!==wanted && pe!==ANY)reasons.push(r.mismatch.positions);
        if(mask!==r.tracking.mask && mask!==MASK_ANY)reasons.push(mask===CAUSAL?r.mismatch.mask:"The registered proof requires "+AtlasMasks.describe(r.tracking.mask)+".");
        if(reasons.length)return {outside:true,why:reasons.join(" ")};
        if(pe===ANY || mask===MASK_ANY)return {label:"Matching completion",why:r.scope};
        return {label:r.kind+" · "+r.label,why:r.claim};
      }
      if(!same)return {outside:true,why:"The theorem indexes a different architecture setup."};
      if(!changes.length)return {label:r.label,why:r.claim};
      if(changes.every(([,v])=>v===ANY || v===MASK_ANY))
        return {label:"Matching completion",why:"The original field values satisfy this query. The indexed claim covers that completion."};
      return {outside:true,why:"Transfer needs a proof for the edited "+[...new Set(changes.map(([id])=>fieldName(id.split(".")[1])))].join(", ")+"."};
    }
    function draw(){
      const task=taskSelect.value,changes=nontrivial(),matches=byId("matching-results"),diff=byId("config-diff");
      const contract=byId("task-contract");
      contract.textContent=task==="any"?"Show results for every task, including architecture-level results.":tasks[task].description;
      if(tasks[task]?.url)contract.append(" ",link(tasks[task].url,"Full task contract"));
      diff.replaceChildren();
      byId("changes-block").hidden=!edits.size;
      if(!edits.size) diff.textContent="Original setup selected.";
      for(const [id,v] of edits) {
        const [s,k]=id.split(".");
        const row=element("p",(k==="architecture"?"Whole model":scopeName(s))+" · "+fieldName(k)+": "+fieldValue(k,baseline[k])+" → "+fieldValue(k,v)+" ");
        const remove=element("button","Remove");
        remove.setAttribute("aria-label","Remove "+scopeName(s)+" "+fieldName(k));
        remove.onclick=()=>{edits.delete(id);commit();};
        row.append(remove);diff.append(row);
      }
      matches.replaceChildren();
      byId("input-trace").hidden=true;
      const projections=element("details","");
      const mapSummary=element("summary","");
      projections.append(mapSummary);
      let count=0, mapCount=0;
      for(const [id,r] of Object.entries(records)){
        if(task!=="any" && !Object.hasOwn(r.tasks,task)) continue;
        const a=assess(id,r,changes);
        if(a.traceSettings)showTrace(a.traceSettings.masks,a.traceSettings.round);
        if(a.outside)continue;
        const article=element("article","");
        const heading=element("h3","");
        heading.append(link(resultUrl(id,r),r.title));
        article.append(element("small",Object.values(r.tasks).join(" · ") || "No task-specific contract indexed"),heading,
          element("strong",a.label),element("p",a.why));
        if(r.projection)article.prepend(element("small",r.kind+" · "));
        if(r.roles.source===setupId || r.roles.target===setupId){
          article.append(element("p",r.roles.source===setupId?"Selected architecture is the simulation source.":"Selected architecture is the simulation target."));
        }
        if(a.label!==r.label && !a.label.includes(r.label))article.append(element("small","Original evidence · "+r.label));
        if(r.verification!==r.label) article.append(element("p",r.verification));
        if(r.condition)article.append(element("p","Conditional on "+r.condition));
        if(id!==pinId)article.append(link(pinUrl(id,r,r.setups.includes(setupId)?setupId:r.setups[0],task),"Explore from this theorem"));
        if(r.projection){
          projections.append(article);
          mapCount++;
        }else{
          matches.append(article);
          count++;
        }
      }
      if(mapCount){
        mapSummary.textContent="Grid answers and architecture bounds ("+mapCount+")";
        projections.open=!count || Boolean(pin?.projection);
        matches.append(projections);
      }
      count+=mapCount;
      byId("result-for-setup").textContent="Matching results ("+count+")";
      if(!count){
        matches.append(element("p",hasSetup?"No indexed result matches this architecture, task, and set of edits.":"Select an architecture to see matching results."));
        if(changes.length && !pin && !parity){
          const nearby=Object.entries(records).find(([,r])=>r.setups.includes(setupId) && (task==="any" || Object.hasOwn(r.tasks,task)));
          if(nearby)matches.append(element("p",assess(...nearby,changes).why));
        }
      }
      const detail=byId("config-verdict");
      detail.replaceChildren();
      if(pin){
        const a=assess(pinId,pin,changes),reasons=[];
        if(setupId!==originalSetup) reasons.push("Architecture changed from "+variants[originalSetup].title+" to "+variants[setupId].title+".");
        if(task!==originalTask) reasons.push(task==="any"?"Any task includes the original selection.":"Selected task: "+taskName(task)+". Original: "+taskName(originalTask)+".");
        if(task!=="any" && !Object.hasOwn(pin.tasks,task))reasons.push("The pinned theorem does not address this task.");
        if(changes.length || a.outside)reasons.push(a.why);
        byId("pin-comparison").textContent=reasons.join(" ") || "Architecture and task match the original selection.";
        byId("restore-pin").disabled=setupId===originalSetup && task===originalTask && !edits.size;
      }
      if(parity && (task==="any" || task==="final-parity") && !count && pinId!==parityId){
        detail.append(element("p",assess(parityId,records[parityId],changes).why));
      }
      const tracking=byId("tracking-comparison"),pe=resolved("pe"),mask=resolved("mask");
      tracking.hidden=!(["track-indexed","track-orderless"].includes(setupId) && [FULL,CAUSAL].includes(mask) &&
        ["none","binary absolute index"].includes(pe) && changes.every(([id])=>["stack.pe","stack.mask"].includes(id)));
      if(!tracking.hidden)tracking.replaceChildren(link("configure.html?"+new URLSearchParams({positions:pe==="none"?"token":"indexed",mask}),"Compare both prefix-product proofs for these positions and mask"));
    }
    function commit() {
      for(const id of [...edits.keys()]){
        const [s,k]=id.split(".");
        if(!allowed(s,k)) edits.delete(id);
      }
      persist();renderControls();draw();
    }
    byId("restore-setup").onclick=()=>{
      edits.clear(); scopeSelect.value="stack"; layer.value=head.value=1;
      commit();
    };
    for(const control of [scopeSelect,layer,head,help]) control.onchange=renderControls;
    byId("trace-word").oninput=draw;
    window.addEventListener("popstate",()=>{restoreTask();loadEdits();renderControls();draw();});
    restoreTask();loadEdits();renderControls();draw();
  } catch(error) {
    root.replaceChildren(element("h1","Configuration unavailable"),element("p",error.message),link("configure.html","Open a registered setup"));
  }
})();
